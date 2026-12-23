import TorusFiveArborChordChain
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
namespace ChainGraph
variable {d:ℕ}

variable {f:Site p d≃Fin n}

theorem small (D:p≠q) (K:Big n q) (f:Site p d≃Fin n)
    (A:Finset (Idx (pairs f (link p d)))) (L:A.card≤d):
    Lifts q q p 1 0 (fun i:↥A=>point p q (pairs f (link p d)) i.val):=by
  have B:∃t:Fin (d+1),Sum.inl (f (skip p t))∉A:=by
    by_contra! R
    have H:(univ:Finset (Fin (d+1))).card≤A.card:=by
      apply card_le_card_of_injOn (fun i=>Sum.inl (f (skip p i))) (fun _ _=>R _)
      intro i _ j _ E
      have W:=f.injective (Sum.inl.inj E)
      exact Fin.ext (Nat.succ.inj (congrArg (fun z=>z.1.val) W))
    rw [card_univ,Fintype.card_fin] at H
    omega
  obtain ⟨t,T⟩:=B
  refine part (c:=step t) D K f ?_
  intro i j I _ J
  exact almost t i j I (by rintro rfl;exact T J)

theorem unbounded (p d:ℕ) [Fact p.Prime]:
    ∃q:ℕ,q.Prime ∧ p<q ∧ ∃ι:Type,∃_i:Fintype ι,∃g:ι→Point,
      Function.Injective (fun i=>((g i).1:ZMod q)) ∧ ¬Lifts q q p 1 0 g ∧
      ∀A:Finset ι,A.card≤d → Lifts q q p 1 0 (fun i:↥A=>g i.val):=by
  let n:=Fintype.card (Site p d)
  let f:Site p d≃Fin n:=Fintype.equivFin _
  obtain ⟨q,M,Q⟩:=Nat.exists_infinite_primes (p+1+(12*width n).toNat)
  have D:p<q:=by omega
  have K:Big n q:=by unfold Big;omega
  let :Fact q.Prime:=⟨Q⟩
  let G:=pairs f (link p d)
  refine ⟨q,Q,D,Idx G,inferInstance,point p q G,columns D.ne (ordered _ _) K,?_,small D.ne K f⟩
  exact mt (graph (R:=link p d) loop D.ne K f).mp (impossible p d)

end ChainGraph

end Chord

end Torus.Compression.Repair
