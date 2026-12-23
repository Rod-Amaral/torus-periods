import TorusFiveArborOrderLimit
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks Torus.Chain
theorem lateSecond (H:Feasible p 2 (2+L) z) (P:Prefix p 2 L z):
    0<L ∧ Peak p 2 1 (L-1) z:=by
  have:=H.index_le (by decide)
  have:=index_high p (by decide:1<2)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
  rw [show 2+(d+1)=1+(d+1)+1 by omega] at H
  have S:=interior H P (by omega) 0
  have V:¬Prefix p 1 (d+1) (child z (0:F)):=fun C=>(initial C).long (by omega) S
  have I:Within p 0 0 1 z (child z (0:F)) 0:=by
    refine ⟨Nat.pow_pos (prime p).pos,?_⟩
    intro x _ y _
    simpa [put] using dy H.lip (0:F) x y
  have K:=(start (H.restrict 0) (P.down H.lip 0) V).up I
  exact ⟨by omega,by simpa using K⟩

theorem late (H:Feasible p (a+1) (a+1+L) z) (P:Prefix p (a+1) L z):
    Routing p (a+1) L z (fun J=>L-J):=by
  have A:=lateWidth H P
  have B:a≤L:=by
    by_cases U:a=0
    · omega
    have:=H.index_le (by omega)
    have:=index_high p (by omega:1<a+1)
    omega
  constructor
  · intro J _;omega
  · intro J h q
    change L-J<L at q
    have C:a=1:=by omega
    have D:J=1:=by omega
    subst a J
    exact (lateSecond H P).2
  · intro J h q
    change L-J=L at q
    have E:J=0:=by omega
    subst J
    exact ⟨by omega,initial P⟩
  intro J K h₁ h₂
  left
  omega

omit [Fact p.Prime] in
theorem prior (P:¬Prefix p M L z):
    ∃t,t<L ∧ Prefix p M t z ∧ ¬Prefix p M (t+1) z:=by
  induction L with
  | zero=>exact False.elim (P fun _ _ _ _=>by simp)
  | succ L ih=>
    by_cases V:Prefix p M L z
    · exact ⟨L,by omega,V,P⟩
    obtain ⟨t,A,B,D⟩:=ih V
    exact ⟨t,by omega,B,D⟩

#print axioms late

end Orders

end Depth

end Torus.Pencil.Arbor
