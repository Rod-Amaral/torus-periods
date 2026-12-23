import TorusFiveArborChordPairs
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
namespace ChainGraph
variable {d:ℕ}

abbrev Site (p d:ℕ):=Fin (d+2) × ZMod p

def link (p d:ℕ) (x y:Site p d):Prop:=
  (x.1=y.1 ∧ x.2≠y.2) ∨ (x.1.val+1=y.1.val ∧ x.2≠0 ∧ y.2=0) ∨
    (x.1.val=0 ∧ y.1.val=d+1 ∧ x.2=0 ∧ y.2=0)

omit [Fact p.Prime] in
theorem loop (x:Site p d):¬link p d x x:=by
  rintro (⟨_,N⟩|⟨_,N,M⟩|⟨J,K,_,_⟩)
  · exact N rfl
  · exact N M
  omega

variable {C:Site p d→ZMod p}

theorem anchor (A:Paint (link p d) C) (k l:Fin (d+2)) (E:k.val+1=l.val):
    C (k,0)=C (l,0):=by
  have B:Function.Injective (fun i:ZMod p=>C (k,i)):=by
    intro i j I
    by_contra G
    exact A (k,i) (k,j) (.inl ⟨rfl,G⟩) I
  obtain ⟨i,X⟩:=Finite.surjective_of_injective B (C (l,0))
  by_cases L:i=0
  · subst i;exact X
  exact False.elim (A (k,i) (l,0) (.inr (.inl ⟨E,L,rfl⟩)) X)

theorem impossible (p d:ℕ) [Fact p.Prime]:¬∃C:Site p d→ZMod p,Paint (link p d) C:=by
  rintro ⟨C,A⟩
  have L (i:ℕ) (h:i<d+2):C (0,0)=C (⟨i,h⟩,0):=by
    induction i with
    | zero =>rfl
    | succ i ih =>
      have B:i<d+2:=by omega
      exact (ih B).trans (anchor A ⟨i,B⟩ _ rfl)
  exact A (0,0) (⟨d+1,by omega⟩,0) (.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)) (L _ _)

def step (t:Fin (d+1)) (x:Site p d):ZMod p:=
  if x.1.val≤t.val then x.2 else x.2+1

def skip (p:ℕ) (t:Fin (d+1)):Site p d:=(⟨t.val+1,by omega⟩,0)

theorem almost (t:Fin (d+1)) (x y:Site p d) (A:link p d x y) (N:y≠skip p t):
    step t x≠step t y:=by
  rcases A with ⟨L,M⟩|⟨E,L,M⟩|⟨J,K,L,M⟩
  · simp only [step,L]
    split <;>simp [M]
  · have V:y.1.val≠t.val+1:=fun W=>N (Prod.ext (Fin.ext W) M)
    have Q:x.1.val≤t.val ↔ y.1.val≤t.val:=by omega
    simp only [step,Q,M]
    split <;>simp [L]
  have B:t.val<d+1:=t.isLt
  simp [step,J,K,L,M]
  omega

end ChainGraph

end Chord

end Torus.Compression.Repair
