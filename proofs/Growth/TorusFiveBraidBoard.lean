import TorusFivePairedBeamExists

namespace Torus.Paired.Braid
open Finset Tall Shear
open scoped Classical

structure Board (a p n : ℕ) where
  f : Idx a p → Point
  cap : Cap (W a*p) (H a*n) f

variable {a p n : ℕ} [Fact p.Prime] (B : Board a p n)

def Board.X (i : Idx a p) : ZMod p := (B.f i).1
def Board.Y (i : Idx a p) : ZMod p := (B.f i).2
def Board.proj (t : ZMod p) (i : Idx a p) := B.X i-t*B.Y i
noncomputable def Board.slice (t c : ZMod p) := part univ (B.proj t) c

omit [Fact p.Prime] in
theorem Board.avoid (co : Nat.Coprime 2 (p*n)) {i j l : Idx a p} (ij : i≠j) (il : i≠l) (jl : j≠l)
    (left : Line (W a) (H a) (B.f i) (B.f j) (B.f l))
    (right : Line p n (B.f i) (B.f j) (B.f l)) : False := by
  have cop : Nat.Coprime (W a*H a) (p*n) := (co.pow_left _).mul_left (co.pow_left _)
  exact B.cap _ _ _ ij il jl ((Torus.split cop _ _ _).mpr ⟨left,right⟩)

theorem Board.mem {t c : ZMod p} {i} : i∈B.slice t c ↔ B.proj t i=c := by
  simp [Board.slice,mem_part]

theorem Board.right {t c : ZMod p} {i j l}
    (hi : i∈B.slice t c) (hj : j∈B.slice t c) (hl : l∈B.slice t c) :
    Line p n (B.f i) (B.f j) (B.f l) := by
  have eq (v) : B.proj t v=(↑(B.f v).1:ZMod p)-t*↑((B.f v).2/(1:ℤ)) := by
    simp [Board.proj,Board.X,Board.Y]
  apply Tall.tilt (b:=n) B.f univ 1 (by intro i _ j _;exact Int.modEq_one) t c
    i _ j _ l _ <;> apply mem_part.mpr <;> exact ⟨mem_univ _,(eq _).symm.trans (B.mem.mp (by assumption))⟩

theorem Board.sectionCap (co : Nat.Coprime 2 (p*n)) (t c : ZMod p) (m) (e : Fin m ≃ ↥(B.slice t c)) :
    Cap (W a) (H a) (fun i => B.f (e i)) := by
  intro i j k ij ik jk L
  have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
  exact B.avoid co (inj.ne ij) (inj.ne ik) (inj.ne jk) L
    (B.right (e i).property (e j).property (e k).property)

theorem Board.sectionSize (co : Nat.Coprime 2 (p*n)) (t c : ZMod p) : (B.slice t c).card = 2*W a := by
  have ub (v) (_ : v ∈ (univ : Finset (ZMod p))) : (B.slice t v).card ≤ 2*W a :=
    row_bound (by unfold W;positivity) ⟨_,B.sectionCap co t v _ (equivFin (B.slice t v)).symm⟩
  have sum : ∑ v, (B.slice t v).card = ∑ _v : ZMod p, 2*W a := by
    unfold Board.slice
    rw [Average.total]
    simp [Idx,ZMod.card]
    ring
  exact (sum_eq_sum_iff_of_le ub).mp sum c (mem_univ _)

theorem Board.section (co : Nat.Coprime 2 (p*n)) (t c : ZMod p) :
    ∃ e : Ix 2 (a+1) ≃ ↥(B.slice t c), First (a:=a) (fun j => B.f (e j)) := by
  let e := (equivFinOfCardEq (B.sectionSize co t c)).symm
  exact ⟨e,B.sectionCap co t c _ e⟩

#print axioms Board.section
end Torus.Paired.Braid
