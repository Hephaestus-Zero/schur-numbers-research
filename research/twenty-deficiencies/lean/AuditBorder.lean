import Residues.Border

open ClassicalSchur.Residues
open scoped Classical

#check ThreeShifts.exclude
#check Border.Catalogue
#check Border.second_at_least_twenty
#print axioms ThreeShifts.constraints
#print axioms ThreeShifts.forced
#print axioms ThreeShifts.exclude
#print axioms Border.holes
#print axioms Border.large_gap
#print axioms Border.cover_case
#print axioms Border.small_second
#print axioms Border.second_at_least_twenty

theorem explicit_border (checked : Border.Catalogue) (A B C : Fin 182 → Prop)
    (g : Geometry A B C 136) (sorted : size C ≤ size B) :
    40 ≤ size B := Border.second_at_least_twenty checked g sorted

#print axioms explicit_border
