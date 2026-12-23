import TorusFiveArborDensitySum
namespace Torus.Pencil.Arbor.Depth.Density
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem slots (S:F→Finset ℕ) (g:F→ℕ→F) (size:∀i,#(S i)≤u) (D:2*w≤u)
    (wide:∀i,w<#(S i)) (dense:(p-2)*u+4*w<∑i:F,#(S i))
    (low:∀i:F,∀x∈S i,(∑l:F,∑y∈S l,if l≠i ∧ g l y=g i x then 1 else 0:ℕ)≤w):
    ∀i l:F,∀x∈S i,∀y∈S l,g l y=g i x→l=i:=by
  let row (v i:F) := ((S i).filter (fun x => g i x=v)).card
  let total (v:F) := ∑ i,row v i
  have large {v i:F} (a : 0<row v i) :
      total v ≤ w+row v i := by
    obtain ⟨x,hx⟩ := card_pos.mp a
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    have d := low i x hx
    rw [e] at d
    have er : ∑ l:F, ∑ y∈S l, (if l≠i ∧ g l y=v then 1 else 0:ℕ) =
        ∑ l∈univ.erase i,row v l := by
      rw [←add_sum_erase _ _ (mem_univ i)]
      simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,zero_add]
      apply sum_congr rfl
      intro l hl
      simp [(mem_erase.mp hl).1,row]
    rw [er] at d
    unfold total
    rw [←add_sum_erase _ _ (mem_univ i)]
    omega
  have separate {v:F} (ge:2*w<total v) {i l:F} (a:0<row v i) (b:0<row v l) : l=i := by
    by_contra ne
    have le : row v i+row v l≤total v := by
      unfold total
      rw [←add_sum_erase _ _ (mem_univ i)]
      exact Nat.add_le_add_left (single_le_sum (f:=row v)
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ _⟩)) _
    have := large a
    have := large b
    omega
  have lim (v:F) : total v≤u := by
    by_contra! no
    obtain ⟨i,hi,bi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i,row v i≠0 by
      change total v≠0;omega)
    unfold total at no
    rw [sum_eq_single_of_mem i hi (fun l _ ne => Nat.eq_zero_of_not_pos
      fun d => ne (separate (D.trans_lt no) (Nat.pos_of_ne_zero bi) d))] at no
    exact no.not_ge (by simpa using (card_le_card (filter_subset (fun x => g i x=v) (S i))).trans (size i))

  have eq:∑v:F,total v=∑i:F,#(S i):=by
    unfold total row
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_card_fiberwise_eq_card_filter _ _ (g i)]
    simp
  intro i l x X y Y E
  let v:=g i x
  have P:0<row v i:=card_pos.mpr ⟨x,mem_filter.mpr ⟨X,rfl⟩⟩
  have Q:0<row v l:=card_pos.mpr ⟨y,mem_filter.mpr ⟨Y,E⟩⟩
  by_contra N
  have U:total v≤2*w:=le_of_not_gt (fun M=>N (separate M P Q))
  have V (t:F) (J:t≠v):2*w<total t:=by
    have H:=double total lim J
    rw [eq] at H
    omega
  have small (j:F):row v j≤w:=by
    have B (s:F) (Z:0<row v s) (M:j≠s):row v j≤w:=by
      have L:row v s+row v j≤total v:=by
        unfold total
        rw [←add_sum_erase _ _ (mem_univ s)]
        exact Nat.add_le_add_left (single_le_sum (f:=row v) (fun _ _=>Nat.zero_le _)
          (mem_erase.mpr ⟨M,mem_univ _⟩)) _
      have:=large Z
      omega
    by_cases J:j=i
    · subst j;exact B l Q (Ne.symm N)
    exact B i P J
  have pick (j:F):∃y∈S j,g j y≠v:=by
    by_contra! L
    have T:=small j
    unfold row at T
    rw [filter_true_of_mem L] at T
    exact (wide j).not_ge T
  choose t T Z using pick
  have J:Function.Injective (fun j=>g j (t j)):=by
    intro a b W
    apply separate (V _ (Z b))
    · exact card_pos.mpr ⟨_,mem_filter.mpr ⟨T b,rfl⟩⟩
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨T a,W⟩⟩
  obtain ⟨j,L⟩:=Finite.injective_iff_surjective.mp J v
  exact Z j L

end Torus.Pencil.Arbor.Depth.Density
