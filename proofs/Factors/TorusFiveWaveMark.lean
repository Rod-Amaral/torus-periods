import TorusFiveWaveChord
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

noncomputable def labels (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) :=
  (stripe f u).image fun i => xy p (f i)

omit [Fact q.Prime] in
theorem row_pairs (f:I→Point) (u:Q) :
    (stripe f u).card^2 ≤ (labels p f u).card * debt p f u := by
  let V := stripe f u
  let g (i:I) := xy p (f i)
  let A := labels p f u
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
    exact sum_le_sum (fun i _ => card_le_card (filter_subset_filter _
      (show V⊆univ from subset_univ _)))
  have cmp := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) m
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,total] at cmp
  exact cmp.trans (Nat.mul_le_mul_left _ sqs)

theorem Board.double_mark (h:Board q p f) (u:Q) (thick:2<(pile f u).card) :
    2*(labels p f u).card≤(solo p f u).card^2 := by
  let J := labels p f u
  have pick (x:J) : ∃ i∈stripe f u, xy p (f i)=x.val := mem_image.mp x.property
  choose i ih ie using pick
  have chords (x:J) : ∃ L∈solo p f u, ∃ M∈solo p f u,
      L.1≠M.1 ∧ i x∈ray f univ L ∧ i x∈ray f univ M := by
    let c := col q (f (i x))
    have same := Nat.eq_of_mul_eq_mul_left (Tree.prime q).pos
      ((h.census c u).symm.trans (h.census 0 u))
    exact h.two_chords (c:=c) (mem_booth.mpr ⟨rfl,(mem_filter.mp (ih x)).2⟩)
       (by rw [same];exact thick)
  have pick' (x:J) : ∃ L M:solo p f u, L.val.1≠M.val.1 ∧ i x∈ray f univ L.val ∧
      i x∈ray f univ M.val := by
    obtain ⟨L,hl,M,hm,v⟩ := chords x
    exact ⟨⟨L,hl⟩,⟨M,hm⟩,v⟩
  choose L M ne d e using pick'
  let φ (x:Bool × J) := if x.1 then (L x.2,M x.2) else (M x.2,L x.2)
  have v (x:Bool × J) : (φ x).1.val.1≠(φ x).2.val.1 ∧
      i x.2∈ray f univ (φ x).1.val ∧ i x.2∈ray f univ (φ x).2.val := by
    unfold φ
    split
    · exact ⟨ne _,d _,e _⟩
    exact ⟨(ne _).symm,e _,d _⟩
  have inj : Function.Injective φ := by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have r := v (a,x)
    have t := v (b,y)
    rw [←eq] at t
    have ex : x=y := Subtype.ext (by
      rw [←ie,←ie]
      exact pin r.1 ((mem_filter.mp r.2.1).2.trans (mem_filter.mp t.2.1).2.symm)
        ((mem_filter.mp r.2.2).2.trans (mem_filter.mp t.2.2).2.symm))
    subst y
    have n : L x ≠ M x := fun k => ne x (by rw [k])
    cases a <;> cases b <;> simp_all only [φ,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,and_false,false_and]
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,J,sq] using
    Fintype.card_le_of_injective φ inj

#print axioms Board.double_mark
end Torus.Bridge
