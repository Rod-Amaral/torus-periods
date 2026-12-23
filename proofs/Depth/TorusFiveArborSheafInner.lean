import TorusFiveArborSheafPower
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

theorem unique_input (B:Block p j h σ z g):Set.InjOn σ (range (p^h):Finset ℕ):=by
  intro x X y Y W
  have E:=B.dx _ (mem_range.mp X) _ (mem_range.mp Y)
  rw [W,sub_self] at E
  have T:=(mul_eq_zero.mp E.symm).resolve_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))
  exact Nat.cast_injective (sub_eq_zero.mp T).symm

theorem inputs (B:Block p j h σ z g) (X:x<p^h):
    (range (p^h)).image σ=(range (p^(j+h))).filter (fun y:ℕ=>(p:ℤ)^j∣(y:ℤ)-σ x):=by
  apply eq_of_subset_of_card_le
  · intro y Y
    obtain ⟨w,W,rfl⟩:=mem_image.mp Y
    have Q:=mem_range.mp W
    exact mem_filter.mpr ⟨mem_range.mpr (B.bound _ Q),⟨_,B.dx _ X _ Q⟩⟩
  rw [card_image_iff.mpr (unique_input B),card_range,Tree.residue_size (by omega:j≤j+h),
    Nat.add_sub_cancel_left]

theorem inner (B:Block p j h σ z g) (X:x<p^h)
    (I:∀x<p^h,σ x∈V) (L:∀x∈V,x<p^(j+h)) (d:ℕ):
    (joint p j d z (σ x) V).card=
      ((range (p^h)).filter (fun y=> (p:ℤ)^d∣g y-g x)).card:=by
  let W:=(range (p^h)).filter (fun y=> (p:ℤ)^d∣g y-g x)
  have E:joint p j d z (σ x) V=W.image σ:=by
    ext y
    rw [joint,mem_filter,mem_image]
    constructor
    · rintro ⟨Y,T,M⟩
      obtain ⟨w,D,rfl⟩:=mem_image.mp
        (show y∈(range (p^h)).image σ by rw [inputs B X];exact mem_filter.mpr ⟨mem_range.mpr (L _ Y),T⟩)
      rw [B.dy _ X _ (mem_range.mp D),pow_add,mul_dvd_mul_iff_left
        (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at M
      exact ⟨w,mem_filter.mpr ⟨D,M⟩,rfl⟩
    rintro ⟨w,D,rfl⟩
    obtain ⟨D,M⟩:=mem_filter.mp D
    have Q:=mem_range.mp D
    refine ⟨I w Q,⟨_,B.dx _ X _ Q⟩,?_⟩
    rw [B.dy _ X _ Q,pow_add]
    exact mul_dvd_mul_left _ M
  rw [E,card_image_iff.mpr ((unique_input B).mono (show (↑W:Set ℕ)⊆↑(range (p^h)) from
    filter_subset _ _))]

end Torus.Pencil.Arbor.Depth.Sheaf
