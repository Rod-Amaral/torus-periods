import TorusFiveArborOrderLate
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

open Peaks Torus.Chain
theorem route (H:Feasible p (a+1) (a+1+L) z):∃g,Routing p (a+1) L z g:=by
  induction a using Nat.strong_induction_on generalizing z L with
  | ind a ih=>
    by_cases C:Prefix p (a+1) L z
    · exact ⟨_,late H C⟩
    obtain ⟨t,W,P,B⟩:=prior C
    obtain ⟨b,ba,bt,E,R⟩:=used H P B
    rcases ba.eq_or_lt with rfl|e
    · refine ⟨fun J=>t-J,fun _ _=>by omega,fun J h _=>R J (by omega),?_,?_⟩
      · intro J h q
        change t-J=L at q
        omega
      intro J K A U
      left
      omega
    let l:=a-(b+1)
    have A:a=l+b+1:=by unfold l;omega
    have U:Pocket p (t+1) (b+1) a z:=by
      rw [A] at H P B E ⊢
      exact earlyPocket H P B bt E
    obtain ⟨h,w,T⟩:=Peaks.reduce (.inr (by omega)) H U
    obtain ⟨u,hu,D⟩:=T.data
    have I:Within p (a-(b+1)) (t+1) (b+1) z w u:=⟨hu,D⟩
    have HH:=T.graph
    have N:h=a-(b+1)+1+(L-(t+1)):=by have:=T.cost;omega
    rw [N] at HH
    obtain ⟨g,G⟩:=ih (a-(b+1)) (by omega) HH
    rw [show a+1=b+1+(a-(b+1)+1) by omega] at R ⊢
    rw [show L=t+1+(L-(t+1)) by omega]
    exact ⟨_,G.extend I (by omega) (fun J h=>R J (by omega))⟩

theorem Routing.distinct (R:Routing p M L z g) (U:J<M) (V:K<M) (ne:J≠K):
    g J≠g K:=by
  rcases ne.lt_or_gt with h|h
  · have:=R.blocks J K h V;omega
  have:=R.blocks K J h U;omega

theorem shortAssign (H:Feasible p (a+1) (a+1+L) z) (S:Short p (a+1) L z):
    ∃g,Allocation p (a+1) (a+1+L) z g:=by
  obtain ⟨g,R⟩:=route H
  exact ⟨g,R.regular S⟩

theorem allOrders (H:Feasible p (a+1) n z) (high:a+1≤n):
    ∃g:ℕ→ℕ,(∀J<a+1,g J≤n-(a+1)) ∧ (∀J K,J<a+1 → K<a+1 → J≠K → g J≠g K) ∧
    (∀J K,J<K → K<a+1 → g J+J=g K+K ∨ g J<g K) ∧
    ∀J<a+1,(g J<n-(a+1) ∧ Peak p (a+1) J (g J) z) ∨
      (p=2 ∧ g J=n-(a+1) ∧ a+1≤J+2 ∧ Horizontal p (a+1) J (n-(a+1)) z):=by
  by_cases odd:2<p
  · obtain ⟨g,R⟩:=assign odd H
    exact ⟨g,fun J h=>by have:=R.bound J h;omega,
      fun _ _ U V=>R.distinct U V,R.blocks,
      fun J U=>.inl ⟨by have:=R.bound J U;omega,R.peak J U⟩⟩
  have eq:p=2:=by have:=(prime p).two_le;omega
  obtain ⟨L,rfl⟩:=Nat.exists_eq_add_of_le high
  obtain ⟨g,R⟩:=route H
  rw [Nat.add_sub_cancel_left]
  refine ⟨g,R.bound,fun _ _ U V=>R.distinct U V,R.blocks,?_⟩
  intro J U
  rcases (R.bound J U).lt_or_eq with h|h
  · exact .inl ⟨h,R.peak J U h⟩
  exact .inr ⟨eq,h,R.last J U h⟩

#print axioms route
#print axioms shortAssign
#print axioms allOrders

end Orders

end Depth

end Torus.Pencil.Arbor
