import TorusFiveRelaySix
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)

def Board.Here (F:Board q a b t) (i:Fin t) (x:ZMod 2) (l:ℕ) (P:ℤ) :=
   ∀u,F.h (i,x,u) ≡ P [ZMOD (q^l:ℕ)]
def Board.Away (F:Board q a b t) (i:Fin t) (x:ZMod 2) (l:ℕ) (P:ℤ) :=
   ∀u,¬F.h (i,x,u) ≡ P [ZMOD (q^l:ℕ)]
def Board.Moves (F:Board q a b t) (i:Fin t) (x:ZMod 2) (l:ℕ) :=
   ∃u v,dig q (q^l) (F.h (i,x,u))≠dig q (q^l) (F.h (i,x,v))

theorem SplitPair.calm {f g:ZMod q→ℤ} (h:SplitPair q b f g)
    (H:∀u,f u ≡ P [ZMOD (q^l:ℕ)]) (G:∀u,g u ≡ P [ZMOD (q^l:ℕ)])
    (E:∀u v,dig q (q^l) (f u)=dig q (q^l) (f v)):
    ∀u v,dig q (q^l) (g u)=dig q (q^l) (g v):=by
  obtain ⟨d,_,C,N,B,_⟩:=h
  rcases lt_trichotomy d l with L|rfl|L
  · exact (N 0 (digitEq (Fact.out:q.Prime).pos L ((H 0).trans (G 0).symm))).elim
  · intro u v
    exact (B u v).resolve_left (by rw [←E u v];exact (N u).symm)
  intro u v
  exact digitEq (Fact.out:q.Prime).pos L ((C 0 u).symm.trans (C 0 v))

theorem Board.Here.transfer (H:F.Here i x l P)
    (e:F.h (j,x,u) ≡ P [ZMOD (q^l:ℕ)]) (odd:2<q) : F.Here j x l P:=by
  by_cases ne:i=j
  · exact ne ▸ H
  intro v
  exact ((F.sheet univ x).lock odd (mem_univ i) (mem_univ j) ne
    ((H u).trans e.symm) 0 v).symm.trans (H 0)

theorem Board.Here.dichotomy (H:F.Here i x l P)
    (odd:2<q) (j:Fin t): F.Here j x l P ∨ F.Away j x l P:=by
  by_cases E:F.Away j x l P
  · exact .inr E
  unfold Board.Away at E
  push Not at E
  obtain ⟨u,U⟩:=E
  exact .inl (H.transfer U odd)

#print axioms SplitPair.calm
#print axioms Board.Here.dichotomy

end Torus.Duplex.Ridge
