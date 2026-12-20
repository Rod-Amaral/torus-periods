import TorusFiveNoPeers

/-! A five-entry row and a common nonzero direction supplied from outside. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {s : K}

theorem row_fixed (ht : Valid T) (G : Slice T d univ)
    (sn : s ≠ 0) (out : ∀ k, Outside T (G.idx k) d s) :
    ∃ c : K, ∃ Z : K → ℤ, ∀ k, G.Z k = rep c+5*Z k := by
  have P := G.partial_graph ht (E:={s}) (by simp [sn.symm]) (by
    intro k _ u h
    rw [mem_singleton.mp h]
    exact out k)
  have e (k : K) : (G.Z k:K) = G.val 0 :=
    P.fixed (by rw [card_univ,ZMod.card,card_singleton]) k (mem_univ _) 0 (mem_univ _)
  have dv (k : K) := five_dvd (G.Z k-rep (G.val 0)) (by rw [Int.cast_sub,cast_rep,e k,sub_self])
  choose Z hz using dv
  exact ⟨G.val 0,Z,fun k => by have := hz k;omega⟩

namespace Band
variable (G : Band T 0) {H : Band T 0} {i c : K}

def A (i : K) := G.val i 0
def EvenRows := ∀ i k, G.val i k=G.A i
def Changes := ∀ c, ∃ i, G.A i ≠ c

theorem next_row (ht : Valid T) (f : G.EvenRows) (varies : G.Changes) (i : K) :
    ∃ b : K, ∃ Z : K → ℤ, ∀ k, G.Z i k = rep (G.A i)+5*rep b+25*Z k := by
  obtain ⟨j,hj⟩ := varies (G.A i)
  have ji : j ≠ i := fun e => hj (congrArg G.A e)
  let s := (G.A j-G.A i)/(j-i)
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hj) (sub_ne_zero.mpr ji)
  let R : Slice T 1 univ := {
    le := by decide
    idx := G.idx i
    inj := G.inj i
    Z := G.tail i (G.A i)
    dx := G.horiz i
    dy := fun k _ l _ => by
      rw [G.vert,G.suffix (f i k),G.suffix (f i l)]
      ring
  }
  have out (k : K) : Outside T (R.idx k) 1 s := by
    apply G.another (l:=0) ji
    rw [f,f]
    unfold s
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
    ring
  obtain ⟨b,Z,hz⟩ := row_fixed ht R sn out
  refine ⟨b,Z,fun k => ?_⟩
  have eq : G.tail i (G.A i) k=rep b+5*Z k := hz k
  rw [G.suffix (f i k),eq]
  ring

theorem across_two (diff : (H.t:K) ≠ G.t) (same : H.a=G.a)
    (f : G.EvenRows) (i k j : K) :
    Outside T (G.idx i k) 2 ((H.A j-G.A i)/((H.t:K)-G.t)) := by
  let u := ((H.idx j 0).val:ℤ)-(G.idx i k).val
  have e : (u:K) = (H.t:K)-G.t := by
    unfold u
    rw [H.loc,G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := e.symm ▸ sub_ne_zero.mpr diff
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨q,hq⟩
    exact un (by rw [hq];simp [show (25:K) = 0 by decide])
  apply cover (d:=2) (j:=0) (v:=H.Z j 0-G.Z i k) out (by simp [u]) _ un
  · rw [e,Int.cast_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr diff)]
    exact congrArg (fun r : K => H.A j-r) (f i k)
  rw [G.code,H.code,same]
  ring

#print axioms next_row
#print axioms across_two
end Band
end Torus.Five.Profile
