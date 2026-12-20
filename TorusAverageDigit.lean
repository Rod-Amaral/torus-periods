import TorusAverage

/-! A quadratic sufficient condition for the direction count. -/
namespace Torus.Average
open Tall Repeat
variable {q p : ℕ} [Fact q.Prime] {ι : Type}

def turn (R d : ι → ZMod q) (c : ZMod q) (i : ι) := R i - c*d i

theorem meet {R d : ι → ZMod q} {i j : ι} (h : R i ≠ R j) (ne : d i ≠ d j) :
    ∃ c ∈ slopes q, turn R d c i = turn R d c j := by
  let c := (R i - R j)/(d i - d j)
  have hc : c*(d i-d j) = R i-R j := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have nc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr ne)
  exact ⟨c,Finset.mem_erase.mpr ⟨nc,Finset.mem_univ _⟩,by unfold turn; linear_combination -hc⟩

theorem digit {L : ℕ} (size : 2*(q*L)+4 + ((q-1)*(2*L+4)+L) < p+1)
    (bound : IntersectionBound p) (S : ZMod q → Finset (XY p))
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1)
    (V : Finset ι) (G : ι → XY p) (R d : ι → ZMod q)
    (ne : ∃ r s, S r ≠ S s)
    (hv : ∀ i ∈ V, ∀ s, G i ∈ S s ↔ S (R i) = S s)
    (rows : ∀ r, p+1 ≤ (part V R r).card + L)
    (arcs : ∀ c e, (part V (turn R d c) e).card ≤ p+1 ∧
        (3 ≤ (part V (turn R d c) e).card → Arc ((part V (turn R d c) e).image G) ∧
          ((part V (turn R d c) e).image G).card = (part V (turn R d c) e).card)) :
    ∀ i ∈ V, ∀ j ∈ V, d i = d j := by
  classical
  let w := turn R d
  have hl : L ≤ p+1 := by omega
  have many : q*(p+1-L) ≤ V.card := by
    have hh := Finset.sum_le_sum (s:=Finset.univ)
      (fun r _ => Nat.sub_le_iff_le_add.mpr (rows r))
    rw [total,Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul] at hh
    exact hh
  have hvpos : V.Nonempty := Finset.card_pos.mp
    ((Nat.mul_pos (Tree.prime q).pos (by omega : 0 < p+1-L)).trans_le many)
  have small (c e) := (arcs c e).1
  let group (r : ZMod q) (c : ZMod q) (j : ι) := part (part V R r) (w c) (w c j)
  have inside (r c j) (hj : j ∈ V) (far : S (R j) ≠ S r) :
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
      exact far ((hv j hj r).mp (hs (Finset.mem_image.mpr ⟨j,mem_part.mpr ⟨hj,rfl⟩,rfl⟩)))
    have le : B.card ≤ p+1 := small _ _
    have count := bound _ _ (ha r) arc (hc r) (by rw [card];exact le) (by rw [card];exact h) out
    have inc : (group r c j).image G ⊆ S r ∩ B.image G := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨vi,ri⟩ := mem_part.mp (mem_part.mp hi).1
      exact Finset.mem_inter.mpr ⟨(hv i vi r).mpr (congrArg S ri),
        Finset.mem_image.mpr ⟨i,sub hi,rfl⟩⟩
    have inj := (Finset.card_image_iff.mp card).mono (show (group r c j : Set ι) ⊆ B from sub)
    have eq := Finset.card_image_of_injOn inj
    have upper := (Finset.card_le_card inc).trans count
    rw [card,eq] at upper
    change _ ≤ budget _ B.card
    unfold budget
    omega
  have lock (r : ZMod q) (z : ZMod q)
      (heavy : 2*(q*L)+4 < (part (part V R r) d z).card)
      (j) (hj : j ∈ V) (far : S (R j) ≠ S r) : d j = z := by
    by_contra hn
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt heavy)
    obtain ⟨hr,hd⟩ := mem_part.mp hi
    have ri := (mem_part.mp hr).2
    obtain ⟨c,_,he⟩ := meet (R:=R) (d:=d) (i:=i) (j:=j)
      (fun h => far (congrArg S (h.symm.trans ri))) (fun h => hn (h.symm.trans hd))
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
  obtain ⟨j,hj,hcheap⟩ := chosen V w hl hvpos many small
  obtain ⟨r,far⟩ : ∃ r, S (R j) ≠ S r := by
    obtain ⟨s,t,st⟩ := ne
    by_cases h : S (R j) = S s
    · exact ⟨t,fun e => st (h.symm.trans e)⟩
    exact ⟨s,h⟩
  let U := (part V R r).filter (fun i => d i ≠ d j)
  have inc : U ⊆ (slopes q).biUnion (fun c => group r c j) := by
    intro i hi
    obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hi
    have ri := (mem_part.mp hr).2
    obtain ⟨c,hc,he⟩ := meet (R:=R) (d:=d) (i:=i) (j:=j)
      (fun h => far (congrArg S (h.symm.trans ri))) hd
    exact Finset.mem_biUnion.mpr ⟨c,hc,mem_part.mpr ⟨hr,he⟩⟩
  have minor : U.card ≤ (q-1)*(2*L+4) := (Finset.card_le_card inc).trans
    (Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun c _ => inside r c j hj far)).trans hcheap))
  have heavy : 2*(q*L)+4 < (part (part V R r) d (d j)).card := by
    have eq := Finset.card_filter_add_card_filter_not (s:=part V R r) (fun i => d i = d j)
    change (part (part V R r) d (d j)).card + U.card = _ at eq
    have := rows r
    omega
  have second : 2*(q*L)+4 < (part (part V R (R j)) d (d j)).card := by
    have eq : part (part V R (R j)) d (d j) = part V R (R j) := by
      exact Finset.filter_true_of_mem (fun i hi => lock r _ heavy i (mem_part.mp hi).1
        (by rwa [(mem_part.mp hi).2]))
    rw [eq]
    have := rows (R j)
    omega
  have all (i) (hi : i ∈ V) : d i = d j := by
    by_cases h : S (R i) = S r
    · exact lock (R j) _ second i hi (fun e => far (e.symm.trans h))
    exact lock r _ heavy i hi h
  exact fun i hi k hk => (all i hi).trans (all k hk).symm

#print axioms digit
end Torus.Average
