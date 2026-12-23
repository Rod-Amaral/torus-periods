import TorusFiveArborOrbitRayGoldPaint
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

open Ridge.Rivulet
variable (f:Frame q)

def Frame.col (f:Frame q) (i:I):F:=(f.mat (axis i)).a/(f.mat (axis i)).c
def Frame.row (f:Frame q) (i:I):F:= -(f.mat (axis i)).b/(f.mat (axis i)).c

theorem Frame.lower (i:I):(f.mat (axis i)).c≠0:=by
  intro E
  apply f.free (generator_ne i) none
  change (f.mat (axis i)).app none=none
  simp [Mat.app,top,bot,rep,E]

theorem Frame.top (i:I):f.apply (generator i) none=some (f.col i):=by
  change (f.mat (axis i)).app none=_
  simp [Mat.app,Ridge.Rivulet.top,bot,rep,f.lower,Frame.col]

theorem Frame.distinct_col:Function.Injective f.col:=by
  intro i j E
  by_contra D
  apply f.two_images D none
  rw [f.top,f.top,E]

theorem Frame.diagonal (i:I):(f.mat (axis i)).d= -(f.mat (axis i)).a:=by
  have E:=f.sum (axis i)
  rw [scalar_zero] at E
  simp only [A.atRoot,Int.cast_zero,zero_mul,add_zero,mul_zero] at E
  linear_combination E

theorem Frame.column (i:I):(f.mat (axis i)).c*f.col i=(f.mat (axis i)).a:=by
  unfold Frame.col
  have :=f.lower i
  field_simp

theorem Frame.height (i:I):(f.mat (axis i)).c*f.row i= -(f.mat (axis i)).b:=by
  unfold Frame.row
  have :=f.lower i
  field_simp

theorem Frame.evaluate (i:I) {x:ZMod q} (H:x≠f.col i):
    f.apply (generator i) (some x)=some ((f.col i*x-f.row i)/(x-f.col i)):=by
  have B:=(mul_ne_zero (f.lower i) (sub_ne_zero.mpr H))
  rw [mul_sub,f.column] at B
  change (f.mat (axis i)).app (some x)=_
  simp only [Mat.app,rep,Ridge.Rivulet.top,bot,mul_one,f.diagonal,←sub_eq_add_neg,ite_eq_right B]
  apply congrArg some
  rw [div_eq_div_iff B (sub_ne_zero.mpr H)]
  linear_combination (f.row i-x^2)*(f.column i)+
    (x-f.col i)*(f.height i)

theorem Frame.off (i:I):f.row i≠f.col i^2:=by
  intro E
  apply f.determ (generator i)
  change (f.mat (axis i)).det=0
  rw [Mat.det,f.diagonal]
  have V:=f.height i
  rw [E] at V
  linear_combination -(f.mat (axis i)).c*V +
    ((f.mat (axis i)).c*f.col i+(f.mat (axis i)).a)*(f.column i)

end Torus.Duplex.Gold
