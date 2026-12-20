import TorusFiveMajor

/-! A linear comparison using the largest group of matching labels. -/
namespace Torus.Concentration
open Tall Repeat Average
variable {q p : ℕ} [Fact q.Prime] {ι : Type}

theorem digit (size : 12*q+4 < p+1)
    (bound : IntersectionBound p) (S : ZMod q → Finset (XY p))
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1)
    (V : Finset ι) (G : ι → XY p) (R d : ι → ZMod q)
    (hv : ∀ i ∈ V, G i ∈ S (R i) ∧ ∃ s, G i ∉ S s)
    (diff : ∀ u r, S u ≠ S r → p+1 ≤ ((part V R u).filter fun i => G i ∉ S r).card + 4)
    (rows : ∀ r, p+1 ≤ (part V R r).card + 4)
    (arcs : ∀ c e, (part V (turn R d c) e).card ≤ p+1 ∧
        (3 ≤ (part V (turn R d c) e).card → Arc ((part V (turn R d c) e).image G) ∧
          ((part V (turn R d c) e).image G).card = (part V (turn R d c) e).card)) :
    ∀ i ∈ V, ∀ j ∈ V, d i = d j := by
  classical
  let w := turn R d
  have hl : 4 ≤ p+1 := by omega
  have many : q*(p+1-4) ≤ V.card := by
    have hh := Finset.sum_le_sum (s:=Finset.univ)
      (fun r _ => Nat.sub_le_iff_le_add.mpr (rows r))
    rw [total,Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul] at hh
    exact hh
  have small (c e) := (arcs c e).1
  let group (r : ZMod q) (c : ZMod q) (j : ι) := part (part V R r) (w c) (w c j)
  have inside (r c j) (hj : j ∈ V) (far : G j ∉ S r) :
      (group r c j).card ≤ budget (p+1) (part V (w c) (w c j)).card := by
    let B := part V (w c) (w c j)
    have sub : group r c j ⊆ B := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_part.mp hi
      exact mem_part.mpr ⟨(mem_part.mp h1).1,h2⟩
    by_cases h : 3 ≤ B.card
    case neg =>
      have le := Finset.card_le_card sub
      change _ ≤ budget _ B.card
      unfold budget
      omega
    obtain ⟨arc,card⟩ := (arcs c (w c j)).2 h
    change (B.image G).card = B.card at card
    have out : ¬B.image G ⊆ S r := by
      intro hs
      exact far (hs (Finset.mem_image.mpr ⟨j,mem_part.mpr ⟨hj,rfl⟩,rfl⟩))
    have le : B.card ≤ p+1 := small _ _
    have count := bound _ _ (ha r) arc (hc r) (by rw [card];exact le) (by rw [card];exact h) out
    have inc : (group r c j).image G ⊆ S r ∩ B.image G := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨vi,ri⟩ := mem_part.mp (mem_part.mp hi).1
      exact Finset.mem_inter.mpr ⟨(by rw [← ri]; exact (hv i vi).1),
        Finset.mem_image.mpr ⟨i,sub hi,rfl⟩⟩
    have inj := (Finset.card_image_iff.mp card).mono (show (group r c j : Set ι) ⊆ B from sub)
    have eq := Finset.card_image_of_injOn inj
    have upper := (Finset.card_le_card inc).trans count
    rw [card,eq] at upper
    change _ ≤ budget _ B.card
    unfold budget
    omega
  have lock (r : ZMod q) (z : ZMod q)
      (heavy : 2*(q*4)+4 < (part (part V R r) d z).card)
      (j) (hj : j ∈ V) (far : G j ∉ S r) : d j = z := by
    by_contra hn
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt heavy)
    obtain ⟨hr,hd⟩ := mem_part.mp hi
    have ri := (mem_part.mp hr).2
    obtain ⟨c,_,he⟩ := meet (R:=R) (d:=d) (i:=i) (j:=j)
      (fun h => far (by rw [← ri,h]; exact (hv j hj).1)) (fun h => hn (h.symm.trans hd))
    have sub : part (part V R r) d z ⊆ group r c j := by
      intro l h
      obtain ⟨rh,dh⟩ := mem_part.mp h
      refine mem_part.mpr ⟨rh,?_⟩
      change turn R d c l = turn R d c j
      rw [← he]
      unfold turn
      rw [dh,hd,ri,(mem_part.mp rh).2]
    exact heavy.not_ge ((Finset.card_le_card sub).trans
      ((inside r c j hj far).trans (deficit V (w c) hl many (small c) (w c j))))
  obtain ⟨v,_,hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q × ZMod q))
    (fun t => (cell V R d t.1 t.2).card) Finset.univ_nonempty
  let r := v.1
  let z := v.2
  have two := (Tree.prime q).two_le
  have maj := major size S V G R d hv diff rows small inside r z
    (fun u b => hvmax (u,b) (Finset.mem_univ _))
  have heavy : 2*(q*4)+4 < (part (part V R r) d z).card := by
    unfold cell at maj
    omega
  have second (u) (nu : S u ≠ S r) :
      2*(q*4)+4 < (part (part V R u) d z).card := by
    have sub : ((part V R u).filter fun i => G i ∉ S r) ⊆ part (part V R u) d z := by
      intro i hi
      obtain ⟨hi',outside⟩ := Finset.mem_filter.mp hi
      exact mem_part.mpr ⟨hi',lock r _ heavy i (mem_part.mp hi').1 outside⟩
    have h := Finset.card_le_card sub
    have := diff u r nu
    omega
  have all (i) (hi : i ∈ V) : d i = z := by
    obtain ⟨u,hu⟩ := (hv i hi).2
    by_cases h : S u = S r
    · exact lock r _ heavy i hi (by rwa [← h])
    exact lock u _ (second u h) i hi hu
  exact fun i hi k hk => (all i hi).trans (all k hk).symm

#print axioms digit
end Torus.Concentration
