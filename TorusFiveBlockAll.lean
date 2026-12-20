import TorusFiveDensityAll
import TorusFiveBlock25

/-! No candidate at width 125 can have a varying second digit in every block. -/
#check Torus.Pencil.finite125
#check Torus.Five.Profile.flat125
#check Torus.Five.Profile.block25
#check Torus.Five.Profile.Board.no_allActive
#print axioms Torus.Five.Profile.Board.small
#print axioms Torus.Five.Profile.Form.grid_forbidden
#print axioms Torus.Five.Profile.Board.no_allActive
#print axioms Torus.Five.Profile.block25
