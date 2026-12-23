import TorusFiveArborWeftPeriod
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


structure Board.Link (F:Board q a b t) (i j:Fin t) (x y:ZMod 2) (h:ℕ) (P:ℤ) : Prop where
  xy : x≠y
  ne : i≠j
  a₀ : F.Here i x h P
  a₁ : F.Away i y h P
  b₀ : F.Here j x h P
  b₁ : F.Here j y h P
  still : ¬F.Moves i x h
  varies : F.Moves j y h
  sep : ∀u v,dig q (q^h) (F.h (j,y,u))≠dig q (q^h) (F.h (j,x,v))

def Board.Level (F:Board q a b t) (T:Finset (Fin t)) (d:ℕ):Prop :=
  ∀m:Ix q t,m.1∈T → dig 2 (2^d) (F.h m)=F.bit d m.1 m.2.2

omit [Fact q.Prime] in
theorem Board.Sync.levelSheet (H:F.Sync T d) (L:F.Level T d) (s:ZMod 2):
    Sheet F (fun i u=>s+F.bit d i u) T:=by
  intro i j k hi hj hk u v w
  let I:Ix q t:=(i,s+F.bit d i u,u)
  let J:Ix q t:=(j,s+F.bit d j v,v)
  let K:Ix q t:=(k,s+F.bit d k w,w)
  apply Fair.ray (c:=1) (H J hj I hi) (H K hk I hi)
  · rw [L I hi,L J hj]
    simp [I,J]
  rw [L I hi,L K hk]
  simp [I,K]

theorem Board.Link.flat (W:F.Link i j x y h P) (odd:2<q) (H:F.Sync T d)
    (L:F.Level T d) (hi:i∈T) (hj:j∈T) :
    ∀w,F.bit d i 0=F.bit d i w ∧ F.bit d i 0=F.bit d j w:=by
  obtain ⟨xy,ne,A,B,C,D,N,M,sep⟩:=W
  let s:=x-F.bit d i 0
  let I:=fun l u=>s+F.bit d l u
  have one (w:ZMod q):I j w=x ∨ I j w=y:=(by decide:∀r s t:ZMod 2,s≠t → r=s ∨ r=t) _ _ _ xy
  have S:Sheet F I T:=H.levelSheet L s
  have U:I i 0=x:=sub_add_cancel _ _
  have K (u:ZMod q):F.Here j (I j u) h P:=by
    rcases one u with e|e
    · rwa [e]
    rwa [e]
  have V (w):I i w=x:=S.fixed odd hi hj ne xy A B (K 0) U rfl w
  have G:=S.split odd hi hj ne
  simp only [V] at G
  unfold Board.Moves at N M
  push Not at N
  have Q:=G.calm A (fun w=>K w w) N
  have E:∃w,I j w=x:=by
    by_contra! R
    have L (w):I j w=y:=(one w).resolve_left (R _)
    obtain ⟨v,w,W⟩:=M
    exact W (by simpa only [L] using Q v w)
  obtain ⟨v,X⟩:=E
  intro w
  have W:I j w=x:=(one w).resolve_right (fun L=>sep w v (by simpa only [X,L] using Q w v))
  exact ⟨add_left_cancel (U.trans (V w).symm),add_left_cancel (U.trans W.symm)⟩


theorem Board.Link.split (W:F.Link i j x y h P) (odd:2<q) :
    ∃d,d<a ∧ F.Sync {i,j} d ∧ ¬F.Level {i,j} d:=by
  by_contra Z
  have H (d:ℕ) (hd:d≤a):F.Sync {i,j} d:=by
    induction d with
    | zero=>intro m _ n _;simp [Int.ModEq]
    | succ d ih=>
      have B:=ih (by omega)
      have V:F.Level {i,j} d:=by by_contra C;exact Z ⟨d,hd,B,C⟩
      have U:=W.flat odd B V (by simp) (by simp)
      have Q (m:Ix q t) (hm:m.1∈({i,j}:Finset (Fin t))):dig 2 (2^d) (F.h m)=F.bit d i 0:=by
        rw [V m hm]
        simp only [mem_insert,mem_singleton] at hm
        rcases hm with e|e
        · rw [e,←(U _).1]
        rw [e,←(U _).2]
      intro m hm n hn
      rw [pow_succ]
      exact advance (B m hm n hn) ((Q _ hm).trans (Q _ hn).symm)
  exact W.ne (F.bin_inj W.xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (H a le_rfl (i,x,0) (by simp) (j,x,0) (by simp))))

end
end Torus.Duplex.Ridge
