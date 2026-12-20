import TorusAverageDigit

/-! Quadratic threshold for the common oval argument. -/
namespace Torus.Wide
open Tall Repeat
variable {q a p k : ℕ} {ι : Type}

def Range (q p : ℕ) := (q = 2 ∧ 29 ≤ p) ∨ (4*q-2)^2 ≤ p

theorem smaller (hq : q.Prime) (range : Range q p) : q < p := by
  have two := hq.two_le
  rcases range with h|h
  · omega
  · have := Nat.le_self_pow (show 2 ≠ 0 by decide) (4*q-2)
    omega

private def loss (q : ℕ) := 4 * (q - 1)

private theorem room (hq : q.Prime) (big : (4*q-2)^2 ≤ p) :
    2*(q*loss q)+4 + ((q-1)*(2*loss q+4)+loss q) < p+1 := by
  apply lt_of_eq_of_lt _ (Nat.lt_succ_of_le big)
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hq.pos
  unfold loss
  rw [hi,show 1+i-1=i by omega,show 4*(1+i)-2=4*i+2 by omega]
  ring

variable {S : ZMod q → Finset (XY p)} {R : ι → ZMod q} {G : ι → XY p}

/-- Each private row still contains nearly all of its original points. -/
private theorem private_card [NeZero q] [Fintype ι] (hp : p.Prime)
    (bound : IntersectionBound p)
    (hs : ∀ r, S r = (part Finset.univ R r).image G)
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1)
    (V : Finset ι) (hv : ∀ i, i ∈ V ↔ ∀ s, G i ∈ S s → S (R i) = S s) (r : ZMod q) :
    p + 1 ≤ (part V R r).card + loss q := by
  classical
  let T (s : ZMod q) := if S s = S r then (∅ : Finset (XY p)) else S r ∩ S s
  have card (s : ZMod q) : (T s).card ≤ 4 := by
    unfold T
    split
    · simp
    next h =>
      have ne : ¬ S s ⊆ S r := fun sub =>
        h (Finset.eq_of_subset_of_card_le sub (by rw [hc,hc]))
      have eq := bound _ _ (ha r) (ha s) (hc r) (hc s).le
        (by rw [hc]; have := hp.two_le; omega) ne
      rw [hc] at eq
      omega
  let U := (Finset.univ.erase r).biUnion T
  have small : U.card ≤ loss q := by
    simpa [U,Finset.card_erase_of_mem,loss,Nat.mul_comm] using
      Finset.card_biUnion_le_card_mul (Finset.univ.erase r) T 4 (fun s _ => card s)
  have sub : S r ⊆ (part V R r).image G ∪ U := by
    intro x hx
    have mem := hx
    rw [hs] at mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    have ir := (mem_part.mp hi).2
    by_cases vi : i ∈ V
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨i,mem_part.mpr ⟨vi,ir⟩,rfl⟩))
    rw [hv] at vi
    push Not at vi
    obtain ⟨s,hg,hne⟩ := vi
    rw [ir] at hne
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨s,Finset.mem_erase.mpr ⟨(fun e => hne (congrArg S e.symm)),Finset.mem_univ _⟩,?_⟩))
    rw [show T s = S r ∩ S s by simp [T,Ne.symm hne]]
    exact Finset.mem_inter.mpr ⟨hx,hg⟩
  exact (hc r).symm.le.trans ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le small)))

theorem merge [Fintype ι] [NeZero q] (hq : q.Prime) (hp : p.Prime)
    (range : Range q p)
    (upper : tau p p ≤ p+1) (bound : IntersectionBound p)
    (F : ι × Fin (q^a) → Point) (safe : Safe p (q*q^a) (q^k) Finset.univ G F)
    (fx : ∀ i, ((F i).1 : ZMod q) = R i.1)
    (hs : ∀ r, S r = (part Finset.univ R r).image G)
    (ha : ∀ r, Arc (S r)) (hc : ∀ r, (S r).card=p+1) : ∀ r s, S r = S s := by
  classical
  let V := Finset.univ.filter fun i => ∀ s, G i ∈ S s → S (R i) = S s
  have hv : ∀ i, i ∈ V ↔ ∀ s, G i ∈ S s → S (R i) = S s := by simp [V]
  rcases range with h|h
  · exact Repeat.merge hq hp (.inl h) upper bound F safe fx hs ha hc
  have size := room hq h
  have vc (i) (hi : i ∈ V) (s) : G i ∈ S s ↔ S (R i) = S s := by
    refine ⟨(hv i).mp hi s,fun e => ?_⟩
    rw [← e,hs]
    exact Finset.mem_image.mpr ⟨i,mem_part.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  have hpq := Nat.le_mul_of_pos_left (loss q) hq.pos
  have rows := private_card (R:=R) (G:=G) hp bound hs ha hc V hv
  intro r s
  by_contra rs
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
      have eq := Average.digit size bound S ha hc V G R d ⟨r,s,rs⟩ vc rows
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
  have tot : q*(p+1) ≤ V.card + q*loss q := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => rows r)
    rw [Finset.sum_add_distrib (f:=fun r => (part V R r).card),Average.total] at hh
    simpa using hh
  have big := Nat.mul_le_mul_right (p+1-loss q) hq.two_le
  have eq : q * (p+1-loss q) + q * loss q = q*(p+1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

#print axioms merge
end Torus.Wide
