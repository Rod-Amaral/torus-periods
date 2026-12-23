import TorusFiveArborStretchStrong
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

namespace Stretch
open Torus.Pencil.Arbor.Depth.Orders
variable {x₀ y₀ v₁:ℕ}

def origin (p:ℕ) [Fact p.Prime]:Fin (p^1):=⟨0,Nat.pow_pos (prime p).pos⟩

theorem point (x:Fin (p^a)):points z x (origin p)=Rows.graph p a z x:=by
  simp [points,index,origin,Rows.graph]

theorem full (Q:FixedClass p a (a+d) z x.val):
    (copies p a d (points z x (origin p)) (points z x:Fin (p^1)→Point)).card=p:=by
  have E:copies p a d (points z x (origin p)) (points z x:Fin (p^1)→Point)=univ:=by
    apply eq_univ_of_forall
    intro u
    apply mem_filter.mpr
    refine ⟨mem_univ _,(level x (origin p)).symm.trans (level x u),?_⟩
    rw [point,Int.modEq_iff_dvd]
    simp only [Rows.graph,points,Tree.pt,←mul_sub]
    exact dvd_mul_of_dvd_right (Q _ (Rows.below x u) (same x u)) _
  simp [E]

theorem span (H:Feasible p (a+1) n z)
    (Q:FixedClass p a (a+d) z x.val) (R:FixedClass p a (a+d) z y.val)
    (T:FixedClass p a (a+d) z o.val) (ij:x≠y) (il:x≠o) (jl:y≠o)
    (L:Line (p^a) (p^(a+d)) (Rows.graph p a z x) (Rows.graph p a z y) (Rows.graph p a z o))
    (E:Far p a e (Rows.graph p a z x) (Rows.graph p a z y) (Rows.graph p a z o) W):
    (p:ℤ)^(e+d)∣z y.val-z x.val:=by
  have K:Cap (1*p^(a+1)) (1*p^n) (Function.uncurry (points z :
      Fin (p^a)→Fin (p^1)→Point)):=by simpa only [one_mul] using cap H
  have C:Constant 1 1 (points z : Fin (p^a)→Fin (p^1)→Point):=by
    intro i u v
    simp [Int.modEq_iff_dvd]
  rw [←point,←point,←point] at L E
  have Z:Line 1 1 (points z x (origin p)) (points z y (origin p)) (points z o (origin p)):=
    ⟨0,0,0,0,by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd],
      by simp [Int.modEq_iff_dvd],by simp [Int.modEq_iff_dvd]⟩
  have V:=live (by simp) K C ij il jl Z L E
    (by rw [full Q,full T,pow_one];have:=(prime p).pos;omega)
    (by rw [full R,full T,pow_one];have:=(prime p).pos;omega)
  have B:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  rw [point,point,Fixed,show a+d+1+e=a+(e+d+1) by omega,pow_add _ a,
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ B)] at V
  simp only [Rows.graph,Tree.pt,pow_succ',←mul_sub,Int.mul_dvd_mul_iff_left B] at V
  exact V

#print axioms span

end Stretch

end Column

end Repair

end Torus.Compression
