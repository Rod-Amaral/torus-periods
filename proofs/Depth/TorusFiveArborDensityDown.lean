import TorusFiveArborDensityRigid
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last


theorem count (f:ℕ→F) (A:F) (a:ℕ):
    groupSize p (a+1) f A=∑i:F,groupSize p a (f ∘ put i) A:=by
  unfold groupSize
  simp only [card_filter]
  rw [sum_digits];rfl

theorem descend (L:Lip p z) (P:PartialPrefix p (a+1) d z f A)
    (wide:(p-1)*p^a+w<groupSize p (a+1) f A)
    (dense:(p-2)*p^a+4*w<groupSize p (a+1) f A)
    (few:∀x<p^(a+1),f x=A→load (a+1) d ρ z x≤w) (i:ZMod p):
    PartialPrefix p a d (child z i) (f ∘ put i) A:=by
  let S (j:ZMod p):=(range (p^a)).filter (fun u=>f (put j u)=A)
  let g (j:ZMod p) (u:ℕ):=tint p d z (put j u)-ρ*j
  have B (j:ZMod p) (x:ℕ) (X:x∈S j):
      (∑l:ZMod p,∑y∈S l,if l≠j ∧ g l y=g j x then 1 else 0 : ℕ)≤w:=by
    obtain ⟨U,C⟩:=mem_filter.mp X
    have H:=few _ (put_lt j (mem_range.mp U)) C
    rw [load_step L] at H
    refine le_trans ?_ ((Nat.le_add_right _ _).trans H)
    unfold cross
    apply sum_le_sum
    intro l _
    rw [sum_boole,sum_boole,Nat.cast_id,Nat.cast_id]
    apply card_le_card
    intro y Y
    obtain ⟨V,N,E⟩:=mem_filter.mp Y
    obtain ⟨W,D⟩:=mem_filter.mp V
    refine mem_filter.mpr ⟨W,N,?_⟩
    apply tint_match (U:=(put l y:ℤ)-put j x)
    · rw [Nat.zero_add]
      exact P _ (put_lt j (mem_range.mp U)) C _ (put_lt l (mem_range.mp W)) D
    · simp
    simp only [Nat.zero_add,Int.cast_sub,Int.cast_natCast,put_cast]
    unfold g at E
    linear_combination E
  intro x X C y Y D
  have E:groupSize p (a+1) f A=∑j:F,#(S j):=count f A a
  rw [E] at wide dense
  have K (j:F):#(S j)≤p^a:=(card_filter_le _ _).trans (card_range _).le
  have M:=unique S g K wide dense B i x (mem_filter.mpr ⟨mem_range.mpr X,C⟩)
    y (mem_filter.mpr ⟨mem_range.mpr Y,D⟩)
  have W:=equal_tint (P _ (put_lt i X) C _ (put_lt i Y) D) (sub_left_inj.mp M)
  rw [dy L,pow_succ'] at W
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp W


end Torus.Pencil.Arbor.Depth.Density
