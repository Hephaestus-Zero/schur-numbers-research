#!/usr/bin/env python3
"""Emit the Lean proof of the seven-last capacity certificate.

Run from the repository root:
  uv run --no-project python -I research/seven-last-capacity/generate_lean.py \
      research/seven-last-capacity/cert.json lean/ClassicalSchur/SevenLastCertificate.lean

Every entry is re-derived with verify_cert.py, and the Lean statements use
the derived values. Colours are normalized: the colour of 546 is 5.
"""
import importlib.util
import json
import sys
from itertools import combinations
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("verify_cert", HERE / "verify_cert.py")
vc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vc)

N, K, L = vc.N, vc.K, 5
RAMSEY_MINUS_ONE = vc.RHO


def colour(v):
    return L if v == vc.L else int(v)


def fs(xs):
    xs = sorted(xs)
    return "∅" if not xs else "{" + ",".join(str(x) for x in xs) + "}"


def key_name(A):
    return "cap_" + ("".join(str(a) for a in sorted(A)) or "none")


def lean_finset_nat(xs):
    xs = sorted(xs)
    return "(∅ : Finset ℕ)" if not xs else "({" + ",".join(str(x) for x in xs) + "} : Finset ℕ)"


def lean_colours(A):
    return "(∅ : Finset (Fin 6))" if not A else "({" + ",".join(str(a) for a in sorted(A)) + "} : Finset (Fin 6))"


def hf_block(A, F, indent):
    pad = " " * indent
    lines = [f"{pad}(by", f"{pad}  intro b hb hbL", f"{pad}  fin_cases b"]
    for b in range(6):
        if b in A:
            lines.append(f"{pad}  · exact (hb (by decide)).elim")
        elif b == L:
            lines.append(f"{pad}  · exact (hbL (by decide)).elim")
        else:
            B = frozenset(A | {b})
            lines.append(f"{pad}  · exact Cap.congr (by decide) ({key_name(B)} hs hw hL)")
    lines[-1] += ")"
    return lines


def vec(values):
    return "![" + ", ".join(values) + "]"


def min_cover(leaf, d):
    _, edges = leaf.conflict_edges(d, frozenset())
    verts = sorted({x for ed in edges for x in ed})
    for k in range(len(verts) + 1):
        for C in combinations(verts, k):
            S = set(C)
            if all(u in S or v in S for u, v in edges):
                return sorted(S)
    raise AssertionError("no cover")


def emit_leaf(name, d, out):
    leaf = vc.Leaf(d["colours"])
    K_list = sorted((int(s), colour(v)) for s, v in d["colours"].items())
    ends = sorted(leaf.ends)
    ns = f"Leaf{name[1:]}"
    out.append(f"namespace {ns}")
    out.append("")
    out.append(f"/-- The known colours of leaf {name}. -/")
    out.append("def known : Known := [" + ", ".join(f"({s},{c})" for s, c in K_list) + "]")
    out.append("")
    out.append("section")
    out.append("")
    out.append("variable {c : ℕ → Fin 6} (hs : Setup c known ends) (hw : WellFormed known ends)")
    out.append("  (hL : colOf known 546 = some 5)")
    out.append("include hs hw hL")
    out.append("")
    full = frozenset(range(K))
    out.append(f"theorem {key_name(full)} : Cap c {lean_colours(full)} 1 :=")
    out.append("  Cap.congr (by decide) (hs.all hw hL)")
    out.append("")
    F = {full: 1}
    ent = d["entries"]
    for key in sorted(ent, key=lambda k: (-len(k), k)):
        A = frozenset(int(ch) for ch in key)
        e = ent[key]
        if e["rule"] == "marks":
            got = vc.check_marks(leaf, A, e)
            r = K - len(A)
            n = e["n"]
            g = N // n
            T0 = sorted(e["T0"])
            assert vc.RHO[r] * n < (got + 1) * len(T0)
            out.append(f"theorem {key_name(A)} : Cap c {lean_colours(A)} {got} :=")
            out.append(f"  hs.marks hw hL (r := {r}) (by decide) (g := {g}) (n := {n}) (by norm_num)")
            out.append(f"    (T0 := {lean_finset_nat(T0)})")
            out.append("    (by decide) (by decide) (by decide)")
        else:
            got = vc.check_pivot(leaf, A, e, F)
            rest = [b for b in range(K) if b not in A]
            R = set(e["RL"])
            covers = {b: sorted(e["covers"].get(str(b), [])) for b in rest}
            for b in rest:
                R |= set(covers[b])
            P = [tuple(sorted(p)) for p in e["P"]]
            Fvec = [str(F[frozenset(A | {b})]) if b in rest else "0" for b in range(6)]
            Cvec = [lean_finset_nat(covers.get(b, [])) for b in range(6)]
            Plist = "[" + ", ".join(f"({i},{j})" for i, j in P) + "]"
            out.append(f"theorem {key_name(A)} : Cap c {lean_colours(A)} {got} :=")
            if e["equality"] is None:
                out.append(f"  hs.pivot hw hL {lean_finset_nat(R)} {vec(Cvec)}")
                out.append(f"    {Plist} {vec(Fvec)}")
                out.extend(hf_block(A, F, 4))
                out.append("    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)")
                out.append("    (by decide)")
            else:
                step = e["step"]
                base = 1 + sum(F[frozenset(A | {b})] for b in rest)
                size = base + len(R) - len(P)
                assert size - 1 == got
                gen = "[" + ",".join(str(t) for t in step["sum"]) + "]"
                out.append(f"  hs.pivotDiv hw hL {lean_finset_nat(R)} {vec(Cvec)}")
                out.append(f"    {Plist} {vec(Fvec)}")
                out.extend(hf_block(A, F, 4))
                out.append("    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)")
                out.append(f"    {gen} (by decide) (g := {step['g']}) (size := {size}) (by decide)")
                out.append("    (by decide) (by decide) (by decide) (by decide)")
        out.append("")
        assert got <= e["value"]
        F[A] = got
    caps = []
    covs = []
    for dcol in range(K):
        Cd = min_cover(leaf, dcol)
        covs.append(Cd)
        caps.append(F[frozenset([dcol])])
    out.append("set_option maxRecDepth 100000 in")
    out.append(f"/-- Leaf {name} has no colouring. -/")
    out.append("theorem no_colouring : False :=")
    out.append(f"  hs.leaf_false hw hL {vec([str(x) for x in caps] + ['0'])}")
    out.append(f"    {vec([lean_finset_nat(C) for C in covs] + [lean_finset_nat([])])}")
    out.append("    (by")
    out.append("      intro d hd")
    out.append("      fin_cases d")
    for dcol in range(6):
        if dcol == L:
            out.append("      · exact (hd (by decide)).elim)")
        else:
            out.append(f"      · exact Cap.congr (by decide) ({key_name(frozenset([dcol]))} hs hw hL)")
    out.append("    (by decide) (by decide)")
    out.append("")
    out.append("end")
    out.append("")
    out.append(f"end {ns}")
    out.append("")


def main():
    cert = json.loads(Path(sys.argv[1]).read_text())
    out = [
        "/-",
        "Copyright (c) 2026 Adam McKenna. All rights reserved.",
        "Released under Apache 2.0 license as described in the file LICENSE-APACHE.",
        "Authors: Adam McKenna",
        "-/",
        "import ClassicalSchur.FreeSetLeaf",
        "",
        "/-!",
        "# Capacity certificate for the support (56, 182, 231, 238)",
        "",
        "Generated by `research/seven-last-capacity/generate_lean.py` from",
        "`research/seven-last-capacity/cert.json`. Do not edit by hand.",
        "",
        "Colours are normalized: 546 has colour 5, the sites 315, 308 and 490",
        "have colour 1 and 182 has colour 0. The sites 56, 231 and 238 have",
        "colour 5. Each leaf fixes the colour of 364: 5, a fourth colour 2, or 1.",
        "For each leaf, every entry bounds the `A`-free sets, and `no_colouring`",
        "compares the resulting caps on the matched sites with their number.",
        "-/",
        "",
        "namespace ClassicalSchur.SevenLastCertificate",
        "",
        "open ClassicalSchur.FreeSetCapacity",
        "",
        "/-- The endpoints of the mixed labels 56, 182, 231 and 238. -/",
        "def ends : List ℕ := [" + ",".join(str(t) for t in sorted(vc.Leaf(cert["t1"]["colours"]).ends)) + "]",
        "",
    ]
    for name in ("t1", "t2", "t3"):
        emit_leaf(name, cert[name], out)
    out.append("end ClassicalSchur.SevenLastCertificate")
    Path(sys.argv[2]).write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
