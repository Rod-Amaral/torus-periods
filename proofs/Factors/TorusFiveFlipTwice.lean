import TorusFiveFlipStrip
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)
variable {u:ℕ}
variable {S T:Finset ℕ}

theorem odd_diff (li:l≠i) (x y:ℕ) : ¬(2:ℤ) ∣ (put i y:ℤ)-put l x := by
  intro g
  have q : (put l x:ZMod 2)=put i y := by
    rw [←Int.cast_natCast (put l x),←Int.cast_natCast (put i y),ZMod.intCast_eq_intCast_iff,
      Int.modEq_iff_dvd]
    exact g
  rw [put_cast,put_cast] at q
  exact li q

theorem Feasible.double_strip (h:Feasible 2 (a+2) (2*(a+2)-1) z)
    (li:l≠i) (ss:S⊆range (2^(a+1))) (ts:T⊆range (2^(a+1)))
    (p:S.Nonempty)
    (one:∀ x∈S,∀ y∈S,(2:ℤ)^(a+1)∣z (put l y)-z (put l x))
    (two:∀ x∈S,∀ y∈T,(2:ℤ)^a∣z (put i y)-z (put l x)) :
    2*S.card+T.card≤2*tau (2^(a+1)) (2^(a+2)) := by
  obtain ⟨x,hx⟩ := p
  let w (y:ℕ) := z y + (2:ℤ)^a*y
  let P (y:ℕ) := (2:ℤ)^(a+1) ∣ z (put i y)-z (put l x)
  have cut {g:ℕ→ℤ} {U:Finset ℕ} (hg:Feasible 2 (a+2) (2*(a+2)-1) g) (us:U⊆T)
      (left:∀ y∈S,(2:ℤ)^(a+1)∣g (put l y)-g (put l x))
      (right:∀ y∈U,(2:ℤ)^(a+1)∣g (put i y)-g (put l x)) :
      S.card+U.card ≤ tau (2^(a+1)) (2^(a+2)) := by
    have inj (j:ZMod 2) : Function.Injective (put j) := by
      intro r s e
      unfold put at e
      omega
    have disj : Disjoint (S.image (put l)) (U.image (put i)) := by
      apply disjoint_left.mpr
      intro y sy uy
      obtain ⟨b,_,rfl⟩ := mem_image.mp sy
      obtain ⟨c,_,e⟩ := mem_image.mp uy
      exact odd_diff li b c (by rw [e,sub_self];exact dvd_zero _)
    rw [←card_image_of_injective S (inj l),←card_image_of_injective U (inj i),
      ←card_union_of_disjoint disj]
    apply hg.strip_cap (u:=g (put l x))
    · intro y hy
      rcases mem_union.mp hy with v|v
      · obtain ⟨r,hr,rfl⟩ := mem_image.mp v
        exact mem_range.mpr (put_lt _ (mem_range.mp (ss hr)))
      obtain ⟨r,hr,rfl⟩ := mem_image.mp v
      exact mem_range.mpr (put_lt _ (mem_range.mp (ts (us hr))))
    intro y hy
    rcases mem_union.mp hy with v|v
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp v
      exact left _ hr
    obtain ⟨r,hr,rfl⟩ := mem_image.mp v
    exact right _ hr
  have a1 := cut h (filter_subset P T) (one _ hx) (fun _ hy => (mem_filter.mp hy).2)
  have a2 : S.card+(T.filter (fun y => ¬P y)).card≤tau (2^(a+1)) (2^(a+2)) := by
    apply cut (g:=w) h.shear (filter_subset _ _)
    · intro y hy
      unfold w
      rw [add_sub_add_comm,←mul_sub,dx]
      refine dvd_add (one _ hx _ hy) ?_
      rw [pow_succ]
      exact mul_dvd_mul_left _ (dvd_mul_right _ _)
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨k,eq⟩ := two _ hx _ hy
    unfold P at e
    unfold w
    rw [add_sub_add_comm,←mul_sub,eq,←mul_add,pow_succ]
    rw [eq,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(2:ℤ)≠0))] at e
    have g := odd_diff li x y
    apply mul_dvd_mul_left
    omega
  have total := card_filter_add_card_filter_not (s:=T) P
  omega

#print axioms Feasible.double_strip
end Torus.Pencil
