import TorusFiveArborWordNumber
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

structure Axis (v:Word p k) (i:Fin k):Prop where
  one:v i=1
  prior:∀j< i,v j=0

def atDigit (v:Word p k) (i:Fin k) (x:Word p k) (α:ZMod p):Word p k:=
  fun j=>x j+(α-x i)*v j

theorem direction (L:number y<number x):
    ∃v:Word p k,∃i:Fin k,Axis v i ∧ (y i).val<(x i).val ∧ atDigit v i x (y i)=y:=by
  obtain ⟨i,U,W⟩:=(smaller _ _).mp L
  have B:y i-x i≠0:=sub_ne_zero.mpr (fun E=>U.ne (congrArg ZMod.val E))
  let v:Word p k:=fun j=>(y j-x j)/(y i-x i)
  refine ⟨v,i,⟨div_self B,fun j J=>by simp [v,W j J]⟩,U,?_⟩
  funext j
  simp [atDigit,v,mul_div_cancel₀ _ B]

theorem same (v x:Word p k) (i:Fin k):atDigit v i x (x i)=x:=by
  funext j
  simp [atDigit]

theorem Axis.here (D:Axis v i) (x:Word p k) (α:ZMod p):atDigit v i x α i=α:=by
  simp [atDigit,D.one]

theorem Axis.repeatAt (D:Axis v i) (x:Word p k) (α β:ZMod p):
    atDigit v i (atDigit v i x α) β=atDigit v i x β:=by
  funext j
  simp only [atDigit,D.one]
  ring

theorem Axis.less (D:Axis v i) (x:Word p k) (L:α.val<(x i).val):
    number (atDigit v i x α)<number x:=by
  apply (smaller _ _).mpr
  exact ⟨i,by rwa [D.here],fun j J=>by simp [atDigit,D.prior j J]⟩

def row (A:Finset (Word p k)) (v:Word p k) (i:Fin k) (x:Word p k):Finset (ZMod p):=
  univ.filter fun α=>atDigit v i x α∈A

theorem mem_row:α∈row A v i x ↔ atDigit v i x α∈A:=by simp [row]

theorem presentAt (X:x∈A) (v:Word p k) (i:Fin k):x i∈row A v i x:=
  mem_row.mpr ((same v x i).symm ▸ X)

theorem Axis.row (D:Axis v i) (A:Finset (Word p k)) (x:Word p k) (α:ZMod p):
    Sums.row A v i (atDigit v i x α)=Sums.row A v i x:=by
  ext
  rw [mem_row,mem_row,D.repeatAt]

#print axioms direction

end Torus.Compression.Sums
