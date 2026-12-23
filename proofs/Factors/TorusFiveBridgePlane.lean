import TorusFiveTwinNearby
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

structure Board (q p : ℕ) {I : Type} [Fintype I] (f : I→Point) : Prop where
  odd : 2<q
  lt : q<p
  size : Fintype.card I=q*(p+1)
  cap : Cap (q*p) (q^2*p) f

noncomputable def oval (p : ℕ) (f : I→Point) (t c : Q) :=
  (slice f t c).image (fun i => xy p (f i))

variable (h : Board q p f)
include h

theorem Board.avoid {i j k:I} (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (l : Line q (q^2) (f i) (f j) (f k))
    (d : det (xy p (f i)) (xy p (f j)) (xy p (f k))=0) : False :=
  h.cap i j k ij ik jk ((Torus.split (split_aux (Tree.prime q) (Tree.prime p) h.lt 2) _ _ _).mpr
    ⟨l,(plane_det (Tree.prime p) _ _ _).mpr d⟩)

theorem Board.spectrum (t c:Q) :
    (slice f t c).card=p+1 ∧ Arc (oval p f t c) ∧ (oval p f t c).card=p+1 ∧
    Set.InjOn (fun i => xy p (f i)) ↑(slice f t c) := by
  have res (u:Q) := slice_arc (Tree.prime q) (Tree.prime p) h.lt
    (plane p (Tree.prime p) (h.odd.trans h.lt)).le f h.cap (slice f t u)
    (fun _ hi _ hj _ hk => through ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
      ((mem_filter.mp hk).2.trans (mem_filter.mp hi).2.symm))
  have count : ∑ u, (slice f t u).card = ∑ _u : Q, (p+1) := by
    unfold slice
    rw [sum_card_fiberwise_eq_card_filter univ univ (fun i => shear t (f i))]
    simp [h.size,ZMod.card]
  have size := (sum_eq_sum_iff_of_le (fun u _ => (res u).1)).mp count c (mem_univ _)
  have v := (res c).2 (by rw [size];have := h.odd.trans h.lt;omega)
  exact ⟨size,v.1,v.2.trans size,card_image_iff.mp v.2⟩

theorem Board.limit {J : Type} [Fintype J] (g:J→I) (inj : Function.Injective g)
    {u:Q} (loweq : ∀ i, low q (f (g i))=u)
    (line : ∀ i j k, det (xy p (f (g i))) (xy p (f (g j))) (xy p (f (g k)))=0) :
    Fintype.card J≤q+1 := by
  let e := (Fintype.equivFin J).symm
  have cap : HasCap q q (Fintype.card J) := by
    refine ⟨fun i => Paired.reduce q (f (g (e i))),?_⟩
    intro i j k ij ik jk L
    exact h.avoid (inj.ne (e.injective.ne ij)) (inj.ne (e.injective.ne ik))
      (inj.ne (e.injective.ne jk))
      (Paired.restore ((loweq _).trans (loweq _).symm) ((loweq _).trans (loweq _).symm) L)
      (line _ _ _)
  rw [←plane q (Tree.prime q) h.odd]
  exact le_tau (Tree.prime q).pos cap

#print axioms Board.spectrum
#print axioms Board.limit
end Torus.Bridge
