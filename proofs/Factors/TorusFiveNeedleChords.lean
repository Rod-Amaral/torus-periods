import TorusFiveNeedleRisk
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

omit [Fact q.Prime] in
theorem label_count {V:Finset I} (sub:V⊆stripe f u) :
    V.card^2 ≤ (V.image fun i => xy p (f i)).card * debt p f u := by
  let g (i:I) := xy p (f i)
  let A := V.image g
  let m (z:XY p) := (V.filter fun j => g j=z).card
  have maps : ∀ i∈V, g i∈A := fun _ h => mem_image_of_mem _ h
  have total : ∑ z∈A, m z = V.card := by
    unfold m
    rw [sum_card_fiberwise_eq_card_filter V A g,filter_true_of_mem maps]
  have sqs : ∑ z∈A, m z^2 ≤ debt p f u := by
    have e := sum_fiberwise_of_maps_to' (g:=g) (s:=V) (t:=A) maps m
    simp only [sum_const,smul_eq_mul] at e
    have eq : ∑ z∈A, m z^2 = ∑ i∈V, m (g i) := by simpa only [m,sq] using e
    rw [eq]
    exact le_trans (sum_le_sum (s:=V) (fun i _ => card_le_card (filter_subset_filter
      (fun j => xy p (f j)=xy p (f i)) (subset_univ V)))) (sum_le_sum_of_subset sub)
  have cmp := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) m
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,total] at cmp
  exact cmp.trans (Nat.mul_le_mul_left _ sqs)


omit [Fact q.Prime] in
theorem unique_hit (ne:L≠M) (il:i∈ray f univ L) (im:i∈ray f univ M)
    (jl:j∈ray f univ L) (jm:j∈ray f univ M) :
    xy p (f i)=xy p (f j) := by
  have neq : L.1≠M.1 := by
    intro e
    exact ne (Prod.ext e (by rw [←(mem_filter.mp il).2,e,(mem_filter.mp im).2]))
  exact pin neq ((mem_filter.mp il).2.trans (mem_filter.mp jl).2.symm)
    ((mem_filter.mp im).2.trans (mem_filter.mp jm).2.symm)

omit [Fact q.Prime] in
theorem subray {V:Finset I} : ray f V L ⊆ ray f univ L :=
  filter_subset_filter _ (subset_univ _)

theorem Board.cross_labels (h:Board q p f) (big:2≤(pile f u).card)
    (diff:L∉solo p f u) :
    ((ray f (stripe f u) L).image fun i => xy p (f i)).card ≤ (solo p f u).card := by
  let V := ray f (stripe f u) L
  let A := V.image fun i => xy p (f i)
  have pick (x:A) : ∃ i∈V, xy p (f i)=x.val := mem_image.mp x.property
  choose i ih ie using pick
  have chords (x:A) : ∃ M:solo p f u, i x∈ray f univ M.val := by
    let c := col q (f (i x))
    have same := Nat.eq_of_mul_eq_mul_left (Tree.prime q).pos
      ((h.census c u).symm.trans (h.census 0 u))
    have a : i x ∈ booth f c u := mem_booth.mpr ⟨rfl,(mem_filter.mp (mem_filter.mp (ih x)).1).2⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<((booth f c u).erase (i x)).card by
      rw [card_erase_of_mem a,same];exact Nat.sub_pos_of_lt big)
    obtain ⟨ne,b⟩ := mem_erase.mp hj
    obtain ⟨M,im,jm⟩ := meet (p:=p) (f:=f) (mem_univ (i x)) (mem_univ j)
    exact ⟨⟨M,h.chord a b ne.symm im jm⟩,im⟩
  choose M mark using chords
  have inj : Function.Injective M := by
    intro x y he
    apply Subtype.ext
    rw [←ie,←ie]
    exact unique_hit (L:=L) (M:=(M x).val) (fun e => diff (e.symm ▸ (M x).property))
      (subray (ih x)) (mark x) (subray (ih y)) (he.symm ▸ mark y)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective M inj

theorem Board.dangerous (h:Board q p f) (diff:L∉solo p f u)
    (many:q≤2*(ray f (stripe f u) L).card) : u∈danger p f q := by
  by_cases sm : (pile f u).card<2
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,sm⟩)
  have x := label_count (p:=p) (f:=f) (u:=u) (V:=ray f (stripe f u) L) (filter_subset _ _)
  have y := h.cross_labels (le_of_not_gt sm) diff
  have z := x.trans (Nat.mul_le_mul_right (debt p f u) (y.trans (Nat.le_self_pow (by decide : 2≠0) _)))
  refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
  rw [mul_assoc]
  apply (Nat.pow_le_pow_left many 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left 4 z

#print axioms Board.dangerous
end Torus.Bridge
