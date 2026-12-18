/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Joint

namespace ClassicalSchur.Reflection546

def possible27 : List (Nat × Nat × Nat) := [
  (13,130,234),
  (13,156,169),
  (14,196,231),
  (26,130,195),
  (26,156,208),
  (26,156,221),
  (26,195,208),
  (39,78,234),
  (39,104,260),
  (39,117,156),
  (39,195,234),
  (39,208,260),
  (52,117,130),
  (52,117,260),
  (52,130,234),
  (52,195,208),
  (56,105,238),
  (56,231,238),
  (65,78,104),
  (65,234,247),
  (78,104,260),
  (78,117,195),
  (78,143,221),
  (78,156,195),
  (78,156,234),
  (78,247,260),
  (117,156,234)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
def thirdWitnesses : List (Nat × Nat × Nat × List JointWitness) := [
  (13,26,39,[.direct 1,.direct 2,.direct 3,.direct 16,.direct 2,.direct 2,.direct 3,.direct 16,.direct 1,.direct 2,.direct 3,.direct 19,.direct 2,.direct 2,.direct 3,.combined (.multiplier 3 [[78,468,507]]) (.multiplier 5 [[65,481,507,520]]) (.multiplier 11 [[52,494,520]]) (.unused)]),
  (13,39,260,[.direct 1,.direct 1,.direct 2,.direct 8,.direct 2,.direct 3,.direct 2,.direct 8,.direct 1,.direct 1,.direct 8,.direct 17,.direct 3,.direct 3,.direct 8,.combined (.multiplier 5 [[26,286,520]]) (.multiplier 17 [[26,520,533]]) (.multiplier 19 [[52,494,507,533], [247,286,299,507]]) (.unused)]),
  (21,203,224,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 2,.direct 19,.direct 2,.direct 20,.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 19,.direct 5,.combined (.multiplier 1 [[42,504,525]]) (.multiplier 5 [[245,301,322,525]]) (.multiplier 19 [[119,322,343,427]]) (.unused)]),
  (26,39,104,[.direct 1,.direct 1,.direct 2,.direct 5,.direct 3,.direct 3,.direct 19,.combined (.multiplier 3 [[78,468,507]]) (.multiplier 11 [[52,494,520]]) (.multiplier 5 [[65,481,507,520], [130,416,442,520]]) (.unused),.direct 1,.direct 1,.direct 2,.direct 5,.direct 3,.direct 3,.direct 19,.combined (.multiplier 3 [[78,468,507]]) (.multiplier 11 [[52,494,520]]) (.multiplier 5 [[65,481,507,520], [130,416,442,520]]) (.unused)]),
  (26,39,195,[.direct 1,.direct 1,.direct 2,.direct 2,.direct 3,.direct 16,.direct 16,.direct 16,.direct 1,.direct 1,.direct 2,.direct 2,.direct 3,.direct 29,.direct 17,.combined (.multiplier 16 [[208,338,364,520]]) (.multiplier 17 [[221,325,351,520]]) (.multiplier 19 [[156,351,390], [234,312,351,507]]) (.unused)]),
  (26,39,208,[.direct 1,.direct 1,.direct 2,.direct 5,.direct 3,.direct 3,.direct 17,.combined (.multiplier 3 [[78,468,507]]) (.multiplier 5 [[65,481,507,520]]) (.multiplier 11 [[52,494,520], [234,312,338,520]]) (.unused),.direct 1,.direct 1,.direct 5,.direct 2,.direct 3,.direct 3,.direct 17,.combined (.multiplier 3 [[78,468,507]]) (.multiplier 5 [[65,481,507,520]]) (.multiplier 11 [[52,494,520], [234,312,338,520]]) (.unused)]),
  (26,39,234,[.direct 1,.direct 1,.direct 2,.direct 5,.direct 3,.direct 5,.combined (.multiplier 19 [[195,234,351,507]]) (.multiplier 29 [[78,468,507]]) (.unused) (.unused),.direct 19,.direct 1,.direct 1,.direct 10,.direct 5,.direct 3,.direct 5,.combined (.multiplier 19 [[195,234,351,507]]) (.multiplier 29 [[78,468,507]]) (.unused) (.unused),.direct 19]),
  (26,39,247,[.direct 1,.direct 1,.direct 2,.direct 2,.direct 3,.direct 3,.direct 16,.direct 16,.direct 1,.direct 1,.direct 2,.direct 2,.direct 3,.direct 3,.combined (.multiplier 3 [[78,468,507]]) (.multiplier 5 [[65,481,507,520]]) (.multiplier 11 [[52,494,520]]) (.unused),.direct 17]),
  (26,78,104,[.direct 1,.direct 3,.direct 5,.direct 5,.direct 3,.direct 3,.direct 5,.combined (.multiplier 5 [[130,416,442,520]]) (.multiplier 11 [[52,494,520]]) (.unused) (.unused),.direct 1,.direct 3,.direct 5,.direct 5,.direct 3,.direct 3,.direct 5,.combined (.multiplier 5 [[130,416,442,520]]) (.multiplier 11 [[52,494,520]]) (.unused) (.unused)]),
  (26,78,156,[.direct 1,.direct 11,.direct 5,.direct 11,.direct 3,.direct 17,.direct 19,.combined (.multiplier 11 [[52,494,520]]) (.multiplier 17 [[104,442,468,520]]) (.unused) (.unused),.direct 1,.direct 11,.direct 5,.direct 11,.direct 3,.direct 17,.direct 19,.combined (.multiplier 11 [[52,494,520]]) (.multiplier 17 [[104,442,468,520]]) (.unused) (.unused)]),
  (26,78,195,[.direct 1,.direct 1,.direct 5,.direct 11,.direct 3,.direct 29,.direct 19,.combined (.multiplier 11 [[52,494,520]]) (.multiplier 19 [[156,351,390]]) (.multiplier 29 [[156,390,468]]) (.multiplier 17 [[104,442,468,520], [221,325,351,520]]),.direct 1,.direct 1,.direct 5,.direct 11,.direct 3,.direct 29,.direct 19,.combined (.multiplier 11 [[52,494,520]]) (.multiplier 19 [[156,351,390]]) (.multiplier 29 [[156,390,468]]) (.multiplier 17 [[104,442,468,520], [221,325,351,520]])]),
  (26,91,156,[.direct 1,.direct 1,.direct 2,.direct 1,.direct 3,.direct 17,.direct 3,.combined (.multiplier 3 [[234,312,390]]) (.multiplier 17 [[117,429,455,520]]) (.multiplier 29 [[247,299,390,455]]) (.unused),.direct 1,.direct 1,.direct 3,.direct 1,.direct 3,.direct 17,.direct 3,.combined (.multiplier 3 [[234,312,390]]) (.multiplier 17 [[117,429,455,520]]) (.multiplier 29 [[247,299,390,455]]) (.unused)]),
  (26,156,247,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 3,.combined (.multiplier 1 [[52,494,520]]) (.multiplier 17 [[221,247,325,520]]) (.unused) (.unused),.direct 17,.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 3,.combined (.multiplier 1 [[52,494,520]]) (.multiplier 17 [[221,247,325,520]]) (.unused) (.unused),.direct 17]),
  (26,169,195,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 16,.direct 3,.direct 16,.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 29,.direct 3,.combined (.multiplier 3 [[156,351,390]]) (.multiplier 16 [[208,338,364,520]]) (.multiplier 17 [[221,325,351,520]]) (.unused)]),
  (26,195,247,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 3,.direct 16,.direct 16,.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 3,.direct 29,.combined (.multiplier 1 [[52,494,520]]) (.multiplier 29 [[52,299,494]]) (.multiplier 17 [[104,299,351,442], [221,325,351,520]]) (.unused)]),
  (39,117,260,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 2,.direct 8,.direct 2,.direct 8,.direct 1,.direct 1,.direct 1,.direct 1,.direct 8,.direct 17,.direct 8,.combined (.multiplier 8 [[104,286,364,442]]) (.multiplier 19 [[247,286,299,507]]) (.multiplier 1 [[78,468,507], [156,390,429,507]]) (.unused)]),
  (39,156,234,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 11,.direct 5,.direct 11,.combined (.multiplier 5 [[312,390]]) (.multiplier 11 [[78,312,468]]) (.unused) (.unused),.direct 1,.direct 1,.direct 1,.direct 1,.direct 11,.direct 5,.direct 11,.combined (.multiplier 5 [[312,390]]) (.multiplier 11 [[78,312,468]]) (.unused) (.unused)]),
  (39,208,234,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 2,.direct 5,.combined (.multiplier 1 [[78,468,507]]) (.multiplier 5 [[195,234,351,507]]) (.unused) (.unused),.direct 5,.direct 1,.direct 1,.direct 1,.direct 1,.direct 11,.direct 5,.combined (.multiplier 1 [[78,468,507]]) (.multiplier 5 [[195,234,351,507]]) (.unused) (.unused),.direct 5]),
  (39,221,260,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 2,.direct 8,.direct 2,.direct 8,.direct 1,.direct 1,.direct 1,.direct 1,.direct 8,.direct 17,.direct 8,.combined (.multiplier 1 [[78,468,507]]) (.multiplier 8 [[104,286,364,442]]) (.multiplier 19 [[247,286,299,507]]) (.unused)]),
  (39,234,260,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 2,.direct 8,.direct 19,.combined (.multiplier 1 [[78,468,507]]) (.multiplier 5 [[26,286,520]]) (.multiplier 17 [[78,312,468]]) (.multiplier 19 [[52,286,312,494], [247,286,299,507]]),.direct 1,.direct 1,.direct 1,.direct 1,.direct 11,.direct 17,.direct 19,.combined (.multiplier 1 [[78,468,507]]) (.multiplier 5 [[26,286,520]]) (.multiplier 17 [[78,312,468]]) (.multiplier 19 [[52,286,312,494], [247,286,299,507]])]),
  (52,65,117,[.direct 1,.direct 2,.direct 2,.direct 2,.direct 3,.direct 5,.direct 3,.combined (.multiplier 3 [[234,312,429]]) (.multiplier 10 [[130,182,416,494]]) (.multiplier 29 [[169,377,429,494]]) (.unused),.direct 1,.direct 2,.direct 2,.direct 2,.direct 3,.direct 5,.direct 3,.direct 10]),
  (52,117,156,[.direct 1,.direct 1,.direct 2,.direct 1,.direct 3,.direct 17,.direct 5,.combined (.multiplier 1 [[104,442,494]]) (.multiplier 5 [[234,312,390]]) (.multiplier 17 [[234,312,429]]) (.multiplier 29 [[169,377,429,494], [208,338,390,494]]),.direct 1,.direct 1,.direct 2,.direct 1,.direct 3,.direct 17,.direct 5,.combined (.multiplier 1 [[104,442,494]]) (.multiplier 5 [[234,312,390]]) (.multiplier 17 [[234,312,429]]) (.multiplier 29 [[169,377,429,494], [208,338,390,494]])]),
  (52,117,195,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 17,.direct 5,.combined (.multiplier 10 [[130,182,416,494]]) (.multiplier 29 [[169,377,429,494]]) (.multiplier 17 [[234,312,351,429], [234,312,429]]) (.unused),.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 10,.direct 5,.direct 10]),
  (52,117,221,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 3,.direct 5,.combined (.multiplier 1 [[104,442,494]]) (.multiplier 5 [[104,325,442]]) (.multiplier 29 [[169,377,429,494], [208,325,338,429]]) (.unused),.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 3,.direct 5,.direct 10]),
  (52,156,208,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 3,.direct 11,.combined (.multiplier 1 [[104,442,494]]) (.multiplier 11 [[260,286,338,494]]) (.unused) (.unused),.direct 1,.direct 1,.direct 1,.direct 1,.direct 3,.direct 3,.direct 11,.combined (.multiplier 1 [[104,442,494]]) (.multiplier 11 [[260,286,338,494]]) (.unused) (.unused)]),
  (52,156,234,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 11,.direct 5,.direct 11,.combined (.multiplier 5 [[312,390]]) (.multiplier 17 [[78,312,468]]) (.unused) (.unused),.direct 1,.direct 1,.direct 1,.direct 1,.direct 11,.direct 5,.direct 11,.combined (.multiplier 5 [[312,390]]) (.multiplier 17 [[78,312,468]]) (.unused) (.unused)]),
  (65,78,247,[.direct 1,.direct 1,.direct 5,.direct 5,.direct 2,.direct 2,.direct 17,.combined (.multiplier 11 [[143,403,468,481]]) (.multiplier 17 [[221,299,325,468]]) (.unused) (.unused),.direct 1,.direct 1,.direct 5,.direct 5,.direct 2,.direct 2,.direct 17,.combined (.multiplier 11 [[143,403,468,481]]) (.multiplier 17 [[221,299,325,468]]) (.unused) (.unused)]),
  (65,130,195,[.direct 1,.direct 1,.direct 3,.direct 11,.direct 2,.direct 2,.direct 3,.combined (.multiplier 1 [[416,481]]) (.multiplier 3 [[156,351,390]]) (.multiplier 11 [[260,286,351,481]]) (.unused),.direct 1,.direct 1,.direct 3,.direct 4,.direct 2,.direct 2,.direct 3,.direct 4]),
  (78,91,104,[.direct 1,.direct 1,.direct 2,.direct 1,.direct 5,.direct 5,.direct 5,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 5 [[195,351,442,455]]) (.multiplier 11 [[169,377,455,468]]) (.unused),.direct 1,.direct 1,.direct 3,.direct 1,.direct 5,.direct 5,.direct 5,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 5 [[195,351,442,455]]) (.multiplier 11 [[169,377,455,468]]) (.unused)]),
  (78,91,195,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 11,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 5 [[104,195,442,455]]) (.multiplier 11 [[117,195,429,468], [169,377,455,468]]) (.unused),.direct 17,.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 11,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 5 [[104,195,442,455]]) (.multiplier 11 [[117,195,429,468], [169,377,455,468]]) (.unused),.direct 17]),
  (78,104,169,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 5,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 5 [[65,169,442,481]]) (.multiplier 11 [[91,169,455,468]]) (.unused),.direct 5,.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 5,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 5 [[65,169,442,481]]) (.multiplier 11 [[91,169,455,468]]) (.unused),.direct 5]),
  (78,104,195,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 11,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 11 [[117,195,429,468]]) (.unused) (.unused),.direct 11,.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 11,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 11 [[117,195,429,468]]) (.unused) (.unused),.direct 11]),
  (78,117,156,[.direct 1,.direct 11,.direct 2,.combined (.multiplier 1 [[78,390]]) (.multiplier 5 [[234,312,390]]) (.unused) (.unused),.direct 5,.direct 11,.direct 5,.combined (.multiplier 1 [[390,468]]) (.multiplier 5 [[234,312,390]]) (.unused) (.unused),.direct 1,.direct 11,.direct 2,.combined (.multiplier 1 [[78,390]]) (.multiplier 5 [[234,312,390]]) (.unused) (.unused),.direct 5,.direct 11,.direct 5,.combined (.multiplier 1 [[390,468]]) (.multiplier 5 [[234,312,390]]) (.unused) (.unused)]),
  (78,156,208,[.direct 1,.direct 1,.direct 11,.direct 11,.direct 5,.direct 5,.direct 11,.combined (.multiplier 1 [[390,468]]) (.multiplier 5 [[234,312,390]]) (.unused) (.unused),.direct 1,.direct 1,.direct 11,.direct 11,.direct 5,.direct 5,.direct 11,.combined (.multiplier 1 [[390,468]]) (.multiplier 5 [[234,312,390]]) (.unused) (.unused)]),
  (78,195,208,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 5,.direct 11,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 5 [[156,351,390]]) (.multiplier 17 [[130,338,416]]) (.multiplier 11 [[143,338,351,403], [260,286,338,468]]),.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 5,.direct 11,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 5 [[156,351,390]]) (.multiplier 17 [[130,338,416]]) (.multiplier 11 [[143,338,351,403], [260,286,338,468]])]),
  (78,195,234,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 5,.direct 11,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 11 [[312,468]]) (.unused) (.unused),.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 5,.direct 11,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 11 [[312,468]]) (.unused) (.unused)]),
  (78,234,260,[.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 17,.direct 5,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 17 [[312,468]]) (.unused) (.unused),.direct 1,.direct 1,.direct 1,.direct 1,.direct 5,.direct 17,.direct 5,.combined (.multiplier 1 [[156,390,468]]) (.multiplier 17 [[312,468]]) (.unused) (.unused)]),
  (91,117,156,[.direct 1,.direct 1,.direct 2,.direct 1,.direct 2,.combined (.multiplier 1 [[26,117,455,520]]) (.multiplier 3 [[234,312,390]]) (.multiplier 29 [[247,299,390,455]]) (.unused),.direct 2,.direct 1,.direct 1,.direct 1,.direct 2,.direct 1,.direct 2,.combined (.multiplier 1 [[26,117,455,520]]) (.multiplier 2 [[234,312,390]]) (.multiplier 29 [[247,299,390,455]]) (.unused),.direct 2,.direct 1])]

def lookupThird (a b c : Nat) : List JointWitness :=
  (((thirdWitnesses.find? fun r => r.1=a && r.2.1=b && r.2.2.1=c).map Prod.snd).map Prod.snd).map Prod.snd |>.getD []

def thirdCertified (a b c : Nat) : Bool :=
  possible27.contains (a,b,c) ||
    checkJointChoices [182,a,b,c] (options [182,a,b,c]) (lookupThird a b c)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem verified_third :
    possible65.all (fun (a,b,c) => thirdCertified a b c) = true := by decide +kernel

end ClassicalSchur.Reflection546
