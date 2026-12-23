import TorusFiveArborRepairLive
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

/-- Forbidden equations are translation invariant and use two or three digits. -/
def Equation (S:Event ι p):Prop:=
  ∃i j l:ι,∃m c:ZMod p,i≠l ∧ j≠l ∧ S={x|x l-x i-m*(x j-x i)=c}

theorem Equation.proper (E:Equation S):S≠Set.univ:=by
  obtain ⟨i,j,l,m,c,I,J,rfl⟩:=E
  intro K
  let x:=fun i:ι=>if i=l then c+1 else 0
  have B:x∈{x:ι→ZMod p|x l-x i-m*(x j-x i)=c}:=by rw [K];exact Set.mem_univ _
  simp [x,I,J] at B

theorem Equation.exists (E:Equation S):S.Nonempty:=by
  obtain ⟨i,j,l,m,c,I,J,rfl⟩:=E
  exact ⟨fun i=>if i=l then c else 0,by simp [I,J]⟩

theorem Far.shape (E:Far p a e (g i) (g j) (g l) W)
    (il:i≠l) (jl:j≠l) (L:Line (p^a) (p^b) (g i) (g j) (g l))
    (D:Fixed p a (b+1) e (g i) (g j)):
    Equation (hits g p a b i j l):=by
  refine ⟨i,j,l,↑W,carry p b (g i) (g j) (g l) W,il,jl,?_⟩
  ext x
  exact (E.linear L _ _ _).trans ⟨fun H=>H D,fun H _=>H⟩

omit [Fact p.Prime] in
theorem switch (g:ι→Point) (i j l:ι):
    hits g p a b i j l=hits g p a b i l j:=by
  ext x
  exact ⟨fun H=>swap H,fun H=>swap H⟩

theorem line_shape (il:i≠l) (ij:i≠j) (jl:j≠l)
    (L:Line (p^a) (p^b) (g i) (g j) (g l)):
    hits g p a b i j l=Set.univ ∨ Equation (hits g p a b i j l):=by
  have B {j l:ι} {e:ℕ} {W:ℤ} (E:Far p a e (g i) (g j) (g l) W)
      (I:i≠l) (J:j≠l) (P:Line (p^a) (p^b) (g i) (g j) (g l)):
      hits g p a b i j l=Set.univ ∨ Equation (hits g p a b i j l):=by
    by_cases D:Fixed p a (b+1) e (g i) (g j)
    · exact .inr (E.shape I J P D)
    left
    exact Set.eq_univ_of_forall (fun x=>(E.linear P _ _ _).mpr (fun H=>False.elim (D H)))
  rcases farOr p a (g i) (g j) (g l) with ⟨_,_,E⟩|⟨_,_,E⟩|⟨H,I⟩
  · exact B E il jl L
  · rw [switch]
    exact B E ij jl.symm (swap L)
  left
  apply Set.eq_univ_of_forall
  intro x
  simp only [hits,Set.mem_ofPred_eq]
  apply flat
  · exact H
  exact I

#print axioms Equation.proper
#print axioms line_shape

end Repair

end Torus.Compression
