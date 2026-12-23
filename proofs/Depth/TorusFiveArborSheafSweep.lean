import TorusFiveArborSheafBands
namespace Torus.Pencil.Arbor.Depth.Sheaf
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c : ℕ} {X Z:ℤ}

theorem upto (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (D:(q:F)=r) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:0<h) (J:h≤k+1):
    (V.filter (fun y=>Meets p d q z x y h)).card=p^(b+1-h):=by
  by_cases T:k≤h
  · exact uniform H P R K L C D A G T J
  obtain ⟨w,W,M⟩:=reaches H P R K (by omega) C D A
  exact view H P R S (by omega) W (trim M (by omega)) D

def residual (p d q:ℕ) (X Z:ℤ):ℤ:=Z-(p:ℤ)^d*q*X

omit [Fact p.Prime] in
theorem translate (p d q t j s:ℕ) (X Z:ℤ):
    fits p j (d+t) s X (residual p d q X Z) ↔
      fits p (j+t) d (q+p^t*s) X Z:=by
  rw [fits,fits,residual,Int.modEq_iff_dvd,Int.modEq_iff_dvd,
    show j+(d+t)=j+t+d by omega,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,pow_add _ d t]
  ring_nf

theorem sweep (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (D:(q:F)=r) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:0<t) (J:j+t≤k+1):
    ∑ y∈V,band p j (d+t) ((y:ℤ)-x) (residual p d q ((y:ℤ)-x) (z y-z x)) =
      p^(b+1-t):=by
  unfold band
  rw [sum_comm]
  have E (s:ℕ) (_:s∈range (p^j)):
      (∑y∈V,if fits p j (d+t) s ((y:ℤ)-x) (residual p d q ((y:ℤ)-x) (z y-z x))
          then 1 else 0:ℕ)=p^(b+1-(j+t)):=by
    have I:((q+p^t*s:ℕ):F)=r:=by simp [D,zero_pow S.ne']
    rw [←upto H P R K L C I A G (by omega) J,card_filter]
    refine sum_congr rfl ?_
    intro y _
    have M:fits p j (d+t) s ((y:ℤ)-x) (residual p d q ((y:ℤ)-x) (z y-z x)) ↔
        Meets p d (q+p^t*s) z x y (j+t):=translate _ _ _ _ _ _ _ _
    simp only [M]
  rw [sum_congr rfl E,sum_const,smul_eq_mul,card_range,←pow_add,
    show j+(b+1-(j+t))=b+1-t by omega]

end Torus.Pencil.Arbor.Depth.Sheaf
