import TorusFiveArborBoxFree
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

structure Axis (ι:Type) where
  p:ℕ
  prime:p.Prime
  depth:ℕ
  col:ι→ℤ
  row:ι→ℤ

abbrev Axis.Play (A:Axis ι):={u:ℤ→ℤ // Local (A.p^A.depth) u}

def Axis.fixed (A:Axis ι) (x:ℤ):A.Play:=⟨fun _=>x,constant _ x⟩

def Axis.hit (A:Axis ι) (u:A.Play) (i:ι):Prop:=
  A.col i ≡ u.val (A.row i) [ZMOD ↑(A.p^A.depth:ℕ)]

def Axis.mark (A:Axis ι) (i:ι):ℤ:=A.row i%A.p
def Axis.key (A:Axis ι) (i:ι):ℤ:=A.col i%A.p

def Axis.next (A:Axis ι):Axis ι:=
  ⟨A.p,A.prime,A.depth-1,fun i=>A.col i/A.p,fun i=>A.row i/A.p⟩

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

def piece (A:Axis ι) (S:Finset ι) (x:ℤ):Finset ι:=S.filter (fun i=>A.mark i=x)
def part (A:Axis ι) (S:Finset ι) (x:ℤ):Finset ι:=S.filter (fun i=>A.key i=x)

noncomputable def both (A B:Axis ι) (S:Finset ι) (u:A.Play) (v:B.Play):Finset ι:=
  S.filter (fun i=>A.hit u i ∧ B.hit v i)

def Positive (A B:Axis ι) (S:Finset ι):Prop:=∀u v,(both A B S u v).Nonempty
def Stable (A B:Axis ι) (S:Finset ι):Prop:=∀u u₁ v,
  (both A B S u v).card=(both A B S u₁ v).card
def Single (A B:Axis ι) (S:Finset ι):Prop:=∀u v,(both A B S u v).card=1
def Good (A B:Axis ι) (S:Finset ι):Prop:=
  Positive A B S ∧ (Stable A B S ∨ Stable B A S)
def Wins (A B:Axis ι) (S:Finset ι):Prop:=∃W⊆S,Single A B W

theorem mem :i∈both A B S u v ↔ i∈S ∧ A.hit u i ∧ B.hit v i:=mem_filter

theorem flip (A B:Axis ι) (S:Finset ι) (u:A.Play) (v:B.Play):
    both A B S u v=both B A S v u:=by ext;simp [mem,and_comm]

theorem Positive.flip (P:Positive A B S):Positive B A S:=
  fun v u=>by rw [TwoAxes.flip];exact P u v

theorem Good.flip (P:Good A B S):Good B A S:=⟨P.1.flip,P.2.symm⟩

theorem Single.flip (P:Single A B S):Single B A S:=
  fun v u=>by rw [TwoAxes.flip];exact P u v

theorem Wins.flip (P:Wins A B S):Wins B A S:=by
  obtain ⟨W,T,H⟩:=P
  exact ⟨W,T,H.flip⟩

theorem Axis.every (H:A.depth=0) (u:A.Play) (i:ι):A.hit u i:=by
  simp [Axis.hit,H,Int.modEq_iff_dvd]

theorem Axis.patch (A:Axis ι) (u v:A.Play) (x:ℤ):
    ∃w:A.Play,∀i,A.hit w i ↔ if A.mark i=x then A.hit u i else A.hit v i:=by
  let w:=fun y:ℤ=>if y%A.p=x then u.val y else v.val y
  have P:Local (A.p^A.depth) w:=by
    intro l D X Y R
    obtain ⟨j,J,rfl⟩:=(Nat.dvd_prime_pow A.prime).mp D
    by_cases Z:j=0
    · simp [Z,Int.modEq_iff_dvd]
    have F:X%A.p=Y%A.p:=R.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_pow_self _ Z))
    unfold w
    rw [F]
    split
    · exact u.2 _ D _ _ R
    exact v.2 _ D _ _ R
  refine ⟨⟨w,P⟩,fun i=>?_⟩
  simp only [Axis.hit,w,Axis.mark]
  by_cases K:A.row i%A.p=x <;>simp [K]

#print axioms Axis.patch

end Torus.Projection.Box.TwoAxes
