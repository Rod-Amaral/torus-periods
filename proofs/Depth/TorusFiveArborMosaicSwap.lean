import TorusFiveArborMosaicLink
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


def Board.Apart (F:Board q a b t) (d:ℕ) (i:Fin t) (x y:ZMod 2) (u:ZMod q):Prop:=
  ¬F.h (i,y,u) ≡ F.h (i,x,u) [ZMOD (2^(d+1):ℕ)]

omit [Fact q.Prime] in
theorem Board.Apart.opp (A:F.Apart d i x y u) :F.Apart d i y x u:=fun e=>A e.symm

omit [Fact q.Prime] in
theorem Board.Apart.other (A:F.Apart d i x y u) (xy:x≠y) (ij:i≠j):
    ¬F.h (j,x,u) ≡ F.h (i,x,u) [ZMOD (2^(d+1):ℕ)]:=by
  intro E
  exact (F.ok (i,x,u) (j,x,u) (i,y,u) (by simp [ij]) (by simp [xy]) (by simp [xy])
    (chase E A) (vertical u _ _ _)).2.1 rfl

theorem halves {r s z:ℤ} (U:s ≡ r [ZMOD (2^d:ℕ)]) (V:z ≡ r [ZMOD (2^d:ℕ)])
    (A:¬s ≡ r [ZMOD (2^(d+1):ℕ)]) (B:¬z ≡ r [ZMOD (2^(d+1):ℕ)]):
    z ≡ s [ZMOD (2^(d+1):ℕ)]:=by
  rw [pow_succ] at *
  apply advance (V.trans U.symm)
  exact (by decide:∀r s z:ZMod 2,s≠r→z≠r→z=s) _ _ _ (fun e=>A (advance U e)) (fun e=>B (advance V e))

omit [Fact q.Prime] in
theorem Board.Apart.crossed (A:F.Apart d i x y u) (xy:x≠y) (ij:i≠j)
    (H:F.Sync {i,j} d):
    F.h (j,x,u) ≡ F.h (i,y,u) [ZMOD (2^(d+1):ℕ)]:=
  halves (H (i,y,u) (by simp) (i,x,u) (by simp))
    (H (j,x,u) (by simp) (i,x,u) (by simp)) A (A.other xy ij)

omit [Fact q.Prime] in
theorem Board.Apart.both (A:F.Apart d i x y u) (xy:x≠y) (ij:i≠j)
    (H:F.Sync {i,j} d):F.Apart d j x y u:=by
  intro E
  exact A (((A.crossed xy ij H).symm.trans E.symm).trans (A.opp.crossed xy.symm ij H))

omit [Fact q.Prime] in
theorem Board.Apart.exclude (A:F.Apart d i x y u) (xy:x≠y) (ij:i≠j)
    (H:F.Sync {i,j} d) (il:i≠l) (jl:j≠l):
    ¬F.h (l,x,u) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)]:=by
  intro E
  have K:=halves (H (i,y,u) (by simp) (i,x,u) (by simp)) E A (A.other xy il)
  exact (A.both xy ij H).other xy jl (K.trans (A.crossed xy ij H).symm)

theorem Board.Link.swap (W:F.Link i j x y h P) (odd:2<q):
    ∃d u,d<a ∧ F.Sync {i,j} d ∧ F.Apart d i x y u:=by
  obtain ⟨d,N,H,R⟩:=W.split odd
  refine ⟨d,?_⟩
  by_contra! L
  apply R
  rintro ⟨k,z,v⟩ hk
  have U:¬F.Apart d i x y v:=L v N H
  have V:¬F.Apart d j x y v:=fun Q=>U (Q.both W.xy W.ne.symm (by rwa [pair_comm]))
  have E:¬F.Apart d k x y v:=by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption
  unfold Board.Apart at E
  have B:=digitEq (by decide:0<2) (Nat.lt_succ_self d) (not_not.mp E)
  have f (c:ZMod 2):dig 2 (2^d) (F.h (k,c,v))=dig 2 (2^d) (F.h (k,x,v)):=by
    rcases (by decide:∀x y z:ZMod 2,x≠y→z=x ∨ z=y) x y c W.xy with rfl|rfl
    · rfl
    exact B
  exact (f z).trans (f 0).symm

end
end Torus.Duplex.Ridge
