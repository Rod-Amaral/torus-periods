import TorusFiveArborReciprocalColour
namespace Torus.Pencil.Arbor.Depth.Reciprocal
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

noncomputable def emptyClasses (m a:ℕ) (l:F) (f:ℕ→F) (u:F):Finset ℕ:=
  (range (p^a)).filter (fun k=>∀y<p^m,y≡k [MOD p^a]→f (put l y)≠u)

theorem counts (b a:ℕ) (l:F) (f:ℕ→F) (u:F):
    p^a≤(emptyClasses b a l f u).card+coverage p (a+1) (painted b l f u):=by
  let L (k:ℕ):=∀y<p^b,y≡k [MOD p^a]→f (put l y)≠u
  have E:p^a=(emptyClasses b a l f u).card+((range (p^a)).filter (fun k=>¬L k)).card:=by
    change _= ((range (p^a)).filter L).card+_
    rw [card_filter,card_filter,←sum_add_distrib]
    apply Eq.trans (b:=∑_k∈range (p^a),1)
    · simp
    apply sum_congr rfl
    intro k _
    by_cases J:L k <;>simp [J] <;>simpa [L] using J
  apply le_trans E.le
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn (put l)
  · intro k K
    obtain ⟨X,V⟩:=mem_filter.mp K
    unfold L at V
    push Not at V
    obtain ⟨y,Y,D,C⟩:=V
    have B:put l y≡put l k [MOD p^(a+1)]:=by
      rw [Nat.modEq_iff_dvd,Nat.cast_pow,pow_succ',Tree.dx]
      rw [Nat.modEq_iff_dvd,Nat.cast_pow] at D
      exact mul_dvd_mul_left _ D
    refine mem_image.mpr ⟨put l y,mem_filter.mpr ⟨row_mem.mpr ⟨put_lt l Y,put_cast _ _⟩,C⟩,?_⟩
    exact Eq.trans B (Nat.mod_eq_of_lt (put_lt l (mem_range.mp X)))
  intro x _ y _ E
  simpa only [put_div] using congrArg (fun w:ℕ=>w/p) E

theorem gaps (T:Tint p (j+(a+1)) d z f)
    (S:Solid p (j+a) (f ∘ put i) v₁) (I:i≠l) (K:v₂-v₁=r*(l-i))
    (H:Free p (j+(a+1)) n z) (R:r≠0) (B:Block p j (a+1) σ z g) (J:0<j)
    (X:x<p^(a+1)) (Y:(σ x:F)=i):
    load (a+1) d r g x≤(emptyClasses (j+a) a l f v₂).card:=by
  have:=color_bound T S I K H R B J X Y
  have:=counts (j+a) a l f v₂
  omega

end Torus.Pencil.Arbor.Depth.Reciprocal
