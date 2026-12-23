import TorusFiveArborSheafColours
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

def cluster (p h d:ℕ) (g:ℕ→ℤ) (x:ℕ):Finset ℕ:=
   (range (p^h)).filter (fun y=> (p:ℤ)^d∣g y-g x)

theorem shrink (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U)
    (B:Block p j (h+1) σ z g) (E:j+(h+1)=b+1) (I:∀x<p^(h+1),σ x∈V)
    (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:0<j) (J:j≤k)
    (Y:Lip p g) (T:PartialPrefix p h d (child g i) (f ∘ put i) u)
    (X:x<p^h) (A:f (put i x)=u):
    p*groupSize p h (f ∘ put i) u≤(cluster p (h+1) d g (put i x)).card:=by
  have N:=put_lt i X
  have Q:=power H P R K L C (ZMod.natCast_zmod_val r) (I _ N) (G _ (I _ N)) S
    (Nat.add_le_add_right J 1)
  rw [inner B N I (by rw [E];exact P.inside),pow_one] at Q
  unfold cluster
  rw [Q]
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (σ ∘ put i)
  · intro y M
    obtain ⟨W,F₁⟩:=mem_filter.mp M
    have D:=mem_range.mp W
    have L₁:=put_lt i D
    refine mem_filter.mpr ⟨I _ L₁,⟨_,B.dx _ N _ L₁⟩,?_⟩
    change fits p (j+1) d r.val ((σ (put i y):ℤ)-σ (put i x)) (z (σ (put i y))-z (σ (put i x)))
    rw [B.dx _ N _ L₁,B.dy _ N _ L₁]
    apply scale_fit
    rw [fits,Int.modEq_iff_dvd,Tree.dx,Tree.dy Y,add_comm 1,pow_succ]
    apply dvd_sub
    · obtain ⟨v,Q₁⟩:=show (p:ℤ)∣(p:ℤ)*((y:ℤ)-x) from dvd_mul_right _ _
      rw [Q₁]
      exact ⟨r.val*v,by ring⟩
    rw [mul_comm _ (p:ℤ)]
    exact mul_dvd_mul_left _ (T _ X A _ D F₁)
  intro w W v V M
  have D:put i w=put i v:=unique_input B
    (mem_range.mpr (put_lt i (mem_range.mp (mem_filter.mp W).1)))
    (mem_range.mpr (put_lt i (mem_range.mp (mem_filter.mp V).1))) M
  simpa only [put_div] using congrArg (fun y:ℕ=>y/p) D

end Torus.Pencil.Arbor.Depth.Sheaf
