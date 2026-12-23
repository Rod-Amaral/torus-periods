import TorusFiveArborTangentPath
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
open Torus.Chain.Canopy.Last Torus.Pencil Torus.Square
variable {G : ℕ → ZMod p → ZMod p} {u v : ℕ} {r b : ZMod p}

def cheap (m : ℕ) (G : ℕ → F → F) (u : ℕ) : Prop :=
  #(shades (G u)) < 2 ∨
    (fee m G u:ℚ) + credit p (tones m G).card ≤ credit p (shades (G u)).card

def winners (m : ℕ) (G : ℕ → F → F) := (range (p^m)).filter (cheap m G)

theorem constant_sets {B : F → Finset F} (W : ∀ i, B i = U) (E : 2 ≤ U.card) (i : F) :
    allow B i = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨x,r⟩ R
  obtain ⟨_,N,A⟩ := mem_allow.mp R
  have K : 1 < U.card := E
  have H : ∃ y ∈ U, y ≠ x := by
    by_contra! R
    exact K.not_ge (card_le_one.mpr (fun u X v Y => (R u X).trans (R v Y).symm))
  obtain ⟨y,Y,L⟩ := H
  let j := i+(y-x)/r
  have J : j ≠ i := by
    intro H
    exact (div_ne_zero (sub_ne_zero.mpr L) N)
      (add_left_cancel (show i+(y-x)/r=i+0 by rw [add_zero];exact H))
  apply A j J
  rw [W,show x+r*(j-i)=y by unfold j;rw [add_sub_cancel_left,mul_div_cancel₀ _ N,add_sub_cancel]]
  exact Y

theorem winning (X : u < p^m) (Q : cheap m (branch G i) u)
    (B : (#(allow (family m G) i):ℚ) + credit p (tones (m+1) G).card ≤
        credit p (family m G i).card) : cheap (m+1) G (put i u) := by
  rcases Q with Q|Q
  · exact Or.inl Q
  apply Or.inr
  have M : (fee (m+1) G (put i u):ℚ) ≤
      (fee m (branch G i) u:ℚ) + #(allow (family m G) i) := by exact_mod_cast step X
  change _ ≤ credit p (shades (branch G i u)).card
  exact le_trans (add_le_add_left M _) (by
    rw [add_assoc]
    exact (add_le_add_right B _).trans Q)

theorem part_count (G : ℕ → F → F) (m : ℕ) :
    (winners (m+1) G).card =
      ∑ i : F, #((range (p^m)).filter (fun u => cheap (m+1) G (put i u))) := by
  rw [winners,card_filter,sum_digits]
  simp only [card_filter]

theorem many (m : ℕ) (G : ℕ → F → F) :
    p^m ≤ p^((tones m G).card-1) * (winners m G).card := by
  induction m generalizing G with
  | zero =>
    have Z : tones 0 G = shades (G 0) := by simp [tones,range_one]
    have K : cheap 0 G 0 := by
      right
      simp [fee,options,Z]
    have W : 0 ∈ winners 0 G := mem_filter.mpr ⟨mem_range.mpr (by simp),K⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (Nat.pow_pos (prime p).pos)
      (card_pos.mpr ⟨0,W⟩)).ne'
  | succ m ih =>
    let B := family m G
    by_cases M : ∀ i, 2 ≤ (B i).card
    · by_cases D : ∃ i, (B i).card < (tones (m+1) G).card
      · obtain ⟨i,X,Y⟩ := affordable M (by rw [show B=family m G from rfl,unite];exact D)
        rw [show B=family m G from rfl,unite] at X Y
        have A : (winners m (branch G i)).card ≤ (winners (m+1) G).card := by
          apply card_le_card_of_injOn (put i)
          · intro u W
            obtain ⟨R,H⟩ := mem_filter.mp W
            exact mem_filter.mpr ⟨mem_range.mpr (put_lt i (mem_range.mp R)),
              winning (mem_range.mp R) H Y.le⟩
          exact fun u _ v _ K => by simpa only [put_div] using congrArg (fun n => n / p) K
        rw [pow_succ']
        apply (Nat.mul_le_mul_left p (ih (branch G i))).trans
        rw [←mul_assoc,←pow_succ']
        have P : 2 ≤ #(family m G i) := M i
        change #(family m G i) < _ at X
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (prime p).pos
          (show #(family m G i) - 1 + 1 ≤ #(tones (m+1) G) - 1 by omega)) A
      push Not at D
      have W (i : F) : B i = tones (m+1) G :=
        eq_of_subset_of_card_le (in_union i) (D i)
      have V : 2 ≤ (tones (m+1) G).card := by simpa only [W] using M 0
      rw [part_count,mul_sum,show p^(m+1)=∑ _i : F,p^m by simp [ZMod.card,pow_succ']]
      apply sum_le_sum
      intro i _
      have H := ih (branch G i)
      rw [show tones m (branch G i)=tones (m+1) G from W i] at H
      apply H.trans
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro u K
      obtain ⟨X,Q⟩ := mem_filter.mp K
      refine mem_filter.mpr ⟨X,winning (mem_range.mp X) Q ?_⟩
      rw [constant_sets W V i,card_empty,Nat.cast_zero,zero_add,show family m G i=tones (m+1) G from W i]
    push Not at M
    obtain ⟨i,Z⟩ := M
    by_cases H : #(tones (m+1) G) < 2
    · have E : winners (m+1) G = range (p^(m+1)) := by
        apply Subset.antisymm (filter_subset _ _)
        intro u W
        exact mem_filter.mpr ⟨W,Or.inl
          (lt_of_le_of_lt (card_le_card (on_path (mem_range.mp W))) H)⟩
      rw [E,card_range]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (prime p).pos)
    have A : #(range (p^m)) ≤ (winners (m+1) G).card := by
      apply card_le_card_of_injOn (put i)
      · intro u W
        have X := mem_range.mp W
        exact mem_filter.mpr ⟨mem_range.mpr (put_lt i X),Or.inl
          (lt_of_le_of_lt (card_le_card (on_path (G:=branch G i) X)) Z)⟩
      exact fun u _ v _ K => by simpa only [put_div] using congrArg (fun n => n / p) K
    rw [card_range] at A
    rw [pow_succ']
    exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (prime p).pos (show 1 ≤ (tones (m+1) G).card-1 by omega)) A

theorem few (m : ℕ) (G : ℕ → F → F) :
    p^m ≤ p^(tones m G).card * (winners m G).card :=
  (many m G).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (prime p).pos (by omega)))

#print axioms many
end
end Torus.Chain.Canopy.Tangent
