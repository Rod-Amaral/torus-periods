import TorusFiveFlat25All
import TorusFiveLargePair

/-! No row is constant modulo 125. No third digit has more than
    seventeen occurrences in a block. -/
#check Torus.Pencil.finite125
#check Torus.Five.Profile.flat25
#check Torus.Five.Profile.row_varies125
#check Torus.Five.Profile.Sheet.limit17
#check Torus.Five.Profile.Sheet.eleven_eight
#check Torus.Five.Profile.Sheet.common_pair
#print axioms Torus.Five.Profile.row_varies125
#print axioms Torus.Five.Profile.Sheet.limit17
#print axioms Torus.Five.Profile.Sheet.eleven_eight
#print axioms Torus.Five.Profile.Sheet.common_pair
