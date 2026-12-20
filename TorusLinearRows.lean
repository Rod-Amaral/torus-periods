import TorusFivePeakDigit
import TorusFiveRepeatMerge

/-! A linear sufficient separation between the two primes. -/
namespace Torus.Linear
open Tall Repeat
variable {q a p k : ℕ} {ι : Type}

def Range (q p : ℕ) := (q = 2 ∧ 17 ≤ p) ∨ 12*q+4 ≤ p

theorem smaller (hq : q.Prime) (range : Range q p) : q < p := by
  have two := hq.two_le
  unfold Range at range
  omega

variable {S : ZMod q → Finset (XY p)} {R : ι → ZMod q} {G : ι → XY p}

/-- All points of one oval outside another survive, including those on a third oval. -/
private theorem remaining [Fintype ι] (hp : p.Prime)
    (bound : IntersectionBound p)
    (hs : ∀ r, S r = (part Finset.univ R r).image G)
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1)
    (V : Finset ι) (hv : ∀ i, i ∈ V ↔ ∃ s, G i ∉ S s)
    (u r : ZMod q) (ne : S u ≠ S r) :
    p + 1 ≤ ((part V R u).filter fun i => G i ∉ S r).card + 4 := by
  classical
  have small : (S r ∩ S u).card ≤ 4 := by
    have ns : ¬ S u ⊆ S r := fun sub =>
      ne (Finset.eq_of_subset_of_card_le sub (by rw [hc,hc]))
    have eq := bound _ _ (ha r) (ha u) (hc r) (hc u).le
      (by rw [hc]; have := hp.two_le; omega) ns
    rw [hc] at eq
    omega
  have sub : S u ⊆ ((part V R u).filter fun i => G i ∉ S r).image G ∪ (S r ∩ S u) := by
    intro x hx
    by_cases hr : x ∈ S r
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hr,hx⟩))
    rw [hs] at hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have vi := (hv i).mpr ⟨r, hr⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨mem_part.mpr ⟨vi,(mem_part.mp hi).2⟩,hr⟩,rfl⟩))
  exact (hc u).symm.le.trans ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le small)))

theorem merge [Fintype ι] [NeZero q] (hq : q.Prime) (hp : p.Prime)
    (range : Range q p)
    (upper : tau p p ≤ p+1) (bound : IntersectionBound p)
    (F : ι × Fin (q^a) → Point) (safe : Safe p (q*q^a) (q^k) Finset.univ G F)
    (fx : ∀ i, ((F i).1 : ZMod q) = R i.1)
    (hs : ∀ r, S r = (part Finset.univ R r).image G)
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1) : ∀ r s, S r = S s := by
  classical
  let V := Finset.univ.filter fun i => ∃ s, G i ∉ S s
  have hv : ∀ i, i ∈ V ↔ ∃ s, G i ∉ S s := by simp [V]
  by_cases sz : 12*q+4 ≤ p
  case neg =>
    have h : BinaryCases.Repeated.Range q p := by
      obtain ⟨eq,big⟩ := range.resolve_right sz
      have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 :=
        BinaryCases.small_primes ⟨p,by omega⟩ hp
      exact ⟨eq,by omega⟩
    exact BinaryCases.Repeated.merge hq hp h upper bound F safe fx hs ha hc
  have size : 12*q+4 < p+1 := by omega
  have vc (i) (hi : i ∈ V) : G i ∈ S (R i) ∧ ∃ s, G i ∉ S s := by
    refine ⟨?_,(hv i).mp hi⟩
    rw [hs]
    exact Finset.mem_image.mpr ⟨i,mem_part.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  have diff := remaining (R:=R) (G:=G) hp bound hs ha hc V hv
  intro r s
  by_contra rs
  have rows (u) : p + 1 ≤ (part V R u).card + 4 := by
    obtain ⟨v,hv'⟩ : ∃ v, S u ≠ S v := by
      by_cases he : S u = S r
      · exact ⟨s,fun h => rs (he.symm.trans h)⟩
      exact ⟨r, he⟩
    exact (diff u v hv').trans (Nat.add_le_add_right (Finset.card_filter_le _ _) 4)
  have pmin := hq.two_le
  have enough (r) : 3 ≤ (part V R r).card := by have := rows r; omega
  have ok : Safe p (q*q^a) (q^k) V G F := by
    intro x y z _ _ _
    exact safe x y z (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
  have same (b : ℕ) : ∀ x y, x.1 ∈ V → y.1 ∈ V →
      (F x).2 ≡ (F y).2 [ZMOD (q^b : ℕ)] := by
    induction b with
    | zero => simp [Int.ModEq]
    | succ b ih =>
      let _ : Fact q.Prime := ⟨hq⟩
      let m : ℤ := ↑(q^b : ℕ)
      let d (i : ι) : ZMod q := ↑((F (i,0)).2/m)
      have eq := Concentration.digit size bound S ha hc V G R d vc diff rows
        (fun c => coarse hq hp upper V G R F ok fx enough m ih c)
      have every (u : ι × Fin (q^a)) (hu : u.1 ∈ V) :
          (↑((F u).2/m) : ZMod q) = d u.1 := by
        have hx (x y) (ix : x.1 ∈ part V R (R u.1)) (iy : y.1 ∈ part V R (R u.1)) :
            (F x).1 ≡ (F y).1 [ZMOD q] := by
          rw [← ZMod.intCast_eq_intCast_iff,fx,fx]
          exact (mem_part.mp ix).2.trans (mem_part.mp iy).2.symm
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr
          (single_digit hq V G F ok m _ (fun _ h => (mem_part.mp h).1)
            (enough _) hx ih u.1 (mem_part.mpr ⟨hu,rfl⟩) 0 u.2)
      intro x y hx hy
      have hd : (F x).2/m ≡ (F y).2/m [ZMOD q] := (ZMod.intCast_eq_intCast_iff _ _ _).mp
        ((every x hx).trans ((eq _ hx _ hy).trans (every y hy).symm))
      have he := ((hd.mul_left' (c:=m)).add_left ((F x).2 % m))
      rw [Int.emod_add_mul_ediv, show (F x).2 % m = (F y).2 % m from ih x y hx hy,
        Int.emod_add_mul_ediv] at he
      rw [pow_succ,Nat.cast_mul]
      exact he
  have small : V.card ≤ p+1 := by
    refine (slice hp upper V G (fun _ : ι × Fin (q^a) => 0) ?_).1
    intro x y z ix iy iz _ _ nxy nxz nyz
    apply ok _ _ _ ix iy iz nxy nxz nyz
    exact ⟨(F y).1-(F x).1,(F z).1-(F x).1,1,0,by simp,
      by simpa using (same k y x iy ix).sub_right (F x).2,
      by simp,by simpa using (same k z x iz ix).sub_right (F x).2⟩
  have tot : q*(p+1) ≤ V.card + q*4 := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => rows r)
    rw [Finset.sum_add_distrib (f:=fun r => (part V R r).card),Average.total] at hh
    simpa using hh
  have big := Nat.mul_le_mul_right (p+1-4) hq.two_le
  have eq : q * (p+1-4) + q * 4 = q*(p+1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

#print axioms merge
end Torus.Linear
