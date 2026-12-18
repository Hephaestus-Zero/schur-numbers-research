import ClassicalSchur.FiniteFieldDFTCore
namespace ClassicalSchur.FiniteFieldDFT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometric_offsets : ∀ d : I,
    (∑ k : I, (3 : F) ^ ((k.val * d.val) % 78)) = if d.val = 0 then 78 else 0 := by
  decide
end ClassicalSchur.FiniteFieldDFT
