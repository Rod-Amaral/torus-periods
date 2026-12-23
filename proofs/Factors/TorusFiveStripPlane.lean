import TorusFiveSheetFibers
import TorusFivePairedTrack
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

def col (p : ℕ) (u : Point) : ZMod p := u.1
def low (p : ℕ) (u : Point) : ZMod p := u.2
def high (p : ℕ) (u : Point) : ZMod p := ((u.2/p:ℤ) : ZMod p)
def cell (p : ℕ) (u : Point) : XY p := (col p u, high p u)
def shear (t : P) (u : Point) : P := col p u-t*low p u

structure Grid (q p : ℕ) {I : Type} [Fintype I] (f : I→Point) : Prop where
  left : 2<q
  right : 2<p
  size : Fintype.card I=2*(q*p)
  avoid : ∀ i j k, i≠j → i≠k → j≠k → Line q (q^2) (f i) (f j) (f k) →
    Line p (p^2) (f i) (f j) (f k) → False

omit [Fact q.Prime] [Fact p.Prime] in
theorem Grid.swap (h : Grid q p f) : Grid p q f :=
  ⟨h.right,h.left,by rw [h.size,mul_comm q],fun i j k a b c l r => h.avoid i j k a b c r l⟩

theorem through {t : P} {x y z : Point} (e : shear t y=shear t x) (g : shear t z=shear t x) :
    Line p (p^2) x y z := by
  have eq {w} (k : shear t w=shear t x) :
      w.1-x.1 ≡ (w.2-x.2)*(t.val:ℤ) [ZMOD p] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    unfold shear col low at k
    linear_combination k
  exact ⟨y.2-x.2,z.2-x.2,t.val,1,eq e,by simp,eq g,by simp⟩

theorem restore {x y z : Point} (e : low p y=low p x) (g : low p z=low p x)
    (d : det (cell p x) (cell p y) (cell p z)=0) : Line p (p^2) x y z :=
  Paired.restore e g ((plane_det (Tree.prime p) _ _ _).mpr d)

noncomputable def slice (f : I→Point) (t c : P) := univ.filter (fun i => shear t (f i)=c)

omit [Fact q.Prime] in
theorem Grid.section_cap (h : Grid q p f) (t c : P) :
    HasCap q (q^2) (slice f t c).card := by
  let e := (equivFin (slice f t c)).symm
  have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
  have eq (i) := (mem_filter.mp (e i).property).2
  exact ⟨fun i => f (e i), fun i j k ij ik jk L =>
    h.avoid _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk) L
      (through ((eq j).trans (eq i).symm) ((eq k).trans (eq i).symm))⟩

theorem Grid.size_slice (h : Grid q p f) (t c : P) : (slice f t c).card=2*q := by
  have upper (u) (_ : u∈univ) : (slice f t u).card ≤ 2*q :=
    (le_tau (Tree.prime q).pos (h.section_cap t u)).trans (tau_bound _ _)
  have count : ∑ u, (slice f t u).card = ∑ _u : P, 2*q := by
    unfold slice
    rw [sum_card_fiberwise_eq_card_filter univ univ (fun i => shear t (f i))]
    simp [h.size,ZMod.card]
    ring
  exact (sum_eq_sum_iff_of_le upper).mp count c (mem_univ _)

#print axioms Grid.size_slice
end Torus.Strips
