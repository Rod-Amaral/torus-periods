import TorusFivePairedCount

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical

abbrev W (a : ℕ) := 2^(a+1)
abbrev H (a : ℕ) := 2^(a+1+a)
abbrev Idx (a p : ℕ) := Fin (2*(W a*p))

structure Board (a p : ℕ) where
  f : Idx a p → Point
  cap : Cap (W a*p) (H a*p^2) f

variable {a p : ℕ} [Fact p.Prime] (B : Board a p)

def Board.X (i : Idx a p) : ZMod p := (B.f i).1
def Board.Y (i : Idx a p) : ZMod p := (B.f i).2
def Board.proj (t : ZMod p) (i : Idx a p) := B.X i-t*B.Y i
noncomputable def Board.slice (t c : ZMod p) := part univ (B.proj t) c

theorem Board.avoid (odd : 2<p) {i j l : Idx a p} (ij : i≠j) (il : i≠l) (jl : j≠l)
    (left : Line (W a) (H a) (B.f i) (B.f j) (B.f l))
    (right : Line p (p^2) (B.f i) (B.f j) (B.f l)) : False := by
  have co := (Nat.coprime_primes Nat.prime_two (Tree.prime p)).mpr odd.ne
  have c := co.mul_right (co.pow_right 2)
  have cop : Nat.Coprime (W a*H a) (p*p^2) := (c.pow_left _).mul_left (c.pow_left _)
  exact B.cap _ _ _ ij il jl ((Torus.split cop _ _ _).mpr ⟨left,right⟩)

theorem Board.mem {t c : ZMod p} {i} : i∈B.slice t c ↔ B.proj t i=c := by
  simp [Board.slice,mem_part]

theorem Board.right {t c : ZMod p} {i j l}
    (hi : i∈B.slice t c) (hj : j∈B.slice t c) (hl : l∈B.slice t c) :
    Line p (p^2) (B.f i) (B.f j) (B.f l) := by
  have eq (v) : B.proj t v=(↑(B.f v).1:ZMod p)-t*↑((B.f v).2/(1:ℤ)) := by
    simp [Board.proj,Board.X,Board.Y]
  apply Tall.tilt (b:=p^2) B.f univ 1 (by intro i _ j _;exact Int.modEq_one) t c
    i _ j _ l _ <;> apply mem_part.mpr <;> exact ⟨mem_univ _,(eq _).symm.trans (B.mem.mp (by assumption))⟩

theorem Board.sectionCap (odd : 2<p) (t c : ZMod p) (m) (e : Fin m ≃ ↥(B.slice t c)) :
    Cap (W a) (H a) (fun i => B.f (e i)) := by
  intro i j k ij ik jk L
  have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
  exact B.avoid odd (inj.ne ij) (inj.ne ik) (inj.ne jk) L
    (B.right (e i).property (e j).property (e k).property)

theorem Board.sectionSize (odd : 2<p) (t c : ZMod p) : (B.slice t c).card = 2*W a := by
  have ub (v) (_ : v ∈ (univ : Finset (ZMod p))) : (B.slice t v).card ≤ 2*W a :=
    row_bound (by unfold W;positivity) ⟨_,B.sectionCap odd t v _ (equivFin (B.slice t v)).symm⟩
  have sum : ∑ v, (B.slice t v).card = ∑ _v : ZMod p, 2*W a := by
    unfold Board.slice
    rw [Average.total]
    simp [Idx,ZMod.card]
    ring
  exact (sum_eq_sum_iff_of_le ub).mp sum c (mem_univ _)

theorem Board.section (odd : 2<p) (t c : ZMod p) :
    ∃ e : Ix 2 (a+1) ≃ ↥(B.slice t c), First (a:=a) (fun j => B.f (e j)) := by
  let e := (equivFinOfCardEq (B.sectionSize odd t c)).symm
  exact ⟨e,B.sectionCap odd t c _ e⟩

#print axioms Board.section
end Torus.Paired
