import TorusFiveArborOrbitRayDellPath
namespace Torus.Duplex.Dell
open Finset Forest
open scoped Classical
noncomputable section
variable {α β K L:Type} {n m k h d r a b q:ℕ}

variable [Field K] {u v w:Word h} {i j:Fin h} {x y z a b:K}

def seed (f:Fin h → K) (i:Fin h):K×K:=(f i,(f i)^2)

def beam (x y z:K):Mat K:=⟨z*x,-z*x*y,z,-z*y⟩

theorem single (x:K):base (x,x^2)=beam x x 1:=by
  simp only [base,beam]
  congr 1 <;> ring

theorem join (x y z a:K):(base (x,x^2)).mul (beam y z a)=beam x z (a*(y-x)):=by
  simp only [base,beam,Mat.mul]
  congr 1 <;> ring

theorem rank_one {f:Fin h → K} (I:Function.Injective f) (S:straight (i::w))
    (E:(i::w).getLast?=some j):
    ∃a:K,a≠0 ∧ prod (seed f) (i::w)=beam (f i) (f j) a:=by
  induction w generalizing i with
  | nil=>
    have H:i=j:=by simpa using E
    subst j
    rw [prod_one]
    exact ⟨1,one_ne_zero,single _⟩
  | cons b w ih=>
    have B:(b::w).getLast?=some j:=by simpa [List.getLast?_cons] using E
    have N:i≠b:=List.IsChain.rel S
    obtain ⟨a,A,T⟩:=ih (i:=b) (List.IsChain.tail S) B
    refine ⟨a*(f b-f i),mul_ne_zero A (sub_ne_zero.mpr (I.ne N.symm)),?_⟩
    rw [prod,T]
    exact join _ _ _ _

theorem seed_away {f:Fin h → K} (I:Function.Injective f) (m:ℕ):Away (seed f) m:=by
  intro w _ S N
  obtain ⟨i,u,rfl⟩:=List.exists_cons_of_ne_nil N
  obtain ⟨a,A,E⟩:=rank_one I S (show (i::u).getLast?=some _ from List.getLast?_cons)
  rw [E]
  exact A

theorem seed_safe {f:Fin h → K} (I:Function.Injective f) (m:ℕ):Safe (seed f) m:=by
  intro w _ S
  have N:w≠[]:=fun E=>S.2 (by rw [E];rfl)
  obtain ⟨i,u,rfl⟩:=List.exists_cons_of_ne_nil N
  obtain ⟨_,j,_,J⟩:=ends N
  have B:i≠j:=fun L=>S.2 (by rw [J,List.head?_cons,L])
  obtain ⟨a,A,E⟩:=rank_one I S.1 J
  rw [E]
  have C:(beam (f i) (f j) a).disc=(a*(f i-f j))^2:=by
    simp only [beam,Mat.disc,Mat.tr,Mat.det]
    ring
  rw [C]
  exact pow_ne_zero _ (mul_ne_zero A (sub_ne_zero.mpr (I.ne B)))

end
end Torus.Duplex.Dell
