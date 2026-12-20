import TorusFiveRepeatFixed

/-! Repeated binary slices have the same oval at primes 17, 19 and 23. -/
namespace Torus.BinaryCases.Repeated
open Tall Repeat
variable {q a p k : ℕ} {ι : Type}

def Range (q p : ℕ) := q = 2 ∧ (p = 17 ∨ p = 19 ∨ p = 23)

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
  obtain ⟨rfl,h⟩ := range
  let _ : Fact p.Prime := ⟨hp⟩
  have big : 17 ≤ p := by omega
  have compute : BinaryCases.Rigid.Complete p false ∧ BinaryCases.Rigid.Complete p true := by
    rcases h with rfl|rfl|rfl
    · exact ⟨BinaryCases.Rigid.doneP17,BinaryCases.Rigid.doneH17⟩
    · exact ⟨BinaryCases.Rigid.doneP19,BinaryCases.Rigid.doneH19⟩
    exact ⟨BinaryCases.Rigid.doneP23,BinaryCases.Rigid.doneH23⟩
  have diff := remaining (R:=R) (G:=G) hp bound hs ha hc V hv
  intro r s
  by_contra rs
  have ne : S 0 ≠ S 1 := by
    intro e
    have eq (x : Bit) : S x = S 0 := by
      rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) x with rfl|rfl
      · rfl
      exact e.symm
    exact rs ((eq r).trans (eq s).symm)
  have rows (u) : p + 1 ≤ (part V R u).card + 4 := by
    obtain ⟨v,hv'⟩ : ∃ v, S u ≠ S v := by
      by_cases he : S u = S r
      · exact ⟨s,fun h => rs (he.symm.trans h)⟩
      exact ⟨r, he⟩
    exact (diff u v hv').trans (Nat.add_le_add_right (Finset.card_filter_le _ _) 4)
  have enough (r) : 3 ≤ (part V R r).card := by have := rows r; omega
  have ok : Safe p (2*2^a) (2^k) V G F := by
    intro x y z _ _ _
    exact safe x y z (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
  have same (b : ℕ) : ∀ x y, x.1 ∈ V → y.1 ∈ V →
      (F x).2 ≡ (F y).2 [ZMOD (2^b : ℕ)] := by
    induction b with
    | zero => simp [Int.ModEq]
    | succ b ih =>
      let _ : Fact (Nat.Prime 2) := ⟨hq⟩
      let m : ℤ := ↑(2^b : ℕ)
      let d (i : ι) : ZMod 2 := ↑((F (i,0)).2/m)
      let D : Rows p ι := ⟨S,G,R,V,d,hs,hv,enough,coarse hq hp upper V G R F ok fx enough m ih⟩
      have eq := D.fixed_digit big compute.1 compute.2 ha hc ne
      have every (u : ι × Fin (2^a)) (hu : u.1 ∈ V) :
          (↑((F u).2/m) : ZMod 2) = d u.1 := by
        have hx (x y) (ix : x.1 ∈ part V R (R u.1)) (iy : y.1 ∈ part V R (R u.1)) :
            (F x).1 ≡ (F y).1 [ZMOD (2:ℕ)] := by
          rw [← ZMod.intCast_eq_intCast_iff,fx,fx]
          exact (mem_part.mp ix).2.trans (mem_part.mp iy).2.symm
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr
          (single_digit hq V G F ok m _ (fun _ h => (mem_part.mp h).1)
            (enough _) hx ih u.1 (mem_part.mpr ⟨hu,rfl⟩) 0 u.2)
      intro x y hx hy
      have hd : (F x).2/m ≡ (F y).2/m [ZMOD (2:ℕ)] := (ZMod.intCast_eq_intCast_iff _ _ _).mp
        ((every x hx).trans ((eq _ hx _ hy).trans (every y hy).symm))
      have he := ((hd.mul_left' (c:=m)).add_left ((F x).2 % m))
      rw [Int.emod_add_mul_ediv, show (F x).2 % m = (F y).2 % m from ih x y hx hy,
        Int.emod_add_mul_ediv] at he
      rw [pow_succ,Nat.cast_mul]
      exact he
  have small : V.card ≤ p+1 := by
    refine (slice hp upper V G (fun _ : ι × Fin (2^a) => 0) ?_).1
    intro x y z ix iy iz _ _ nxy nxz nyz
    apply ok _ _ _ ix iy iz nxy nxz nyz
    exact ⟨(F y).1-(F x).1,(F z).1-(F x).1,1,0,by simp,
      by simpa using (same k y x iy ix).sub_right (F x).2,
      by simp,by simpa using (same k z x iz ix).sub_right (F x).2⟩
  have tot : 2*(p+1) ≤ V.card + 2*4 := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => rows r)
    rw [Finset.sum_add_distrib (f:=fun r => (part V R r).card),Average.total] at hh
    simpa using hh
  have big := Nat.mul_le_mul_right (p+1-4) hq.two_le
  have eq : 2 * (p+1-4) + 2 * 4 = 2*(p+1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

#print axioms merge
end Torus.BinaryCases.Repeated
