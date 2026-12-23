import TorusFiveArborWordIndex
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

def mass (A:Finset (Word p k)):ℕ:=∑x∈A,number x

theorem Axis.inj (D:Axis v i) (A:Finset (Word p k)):
    Set.InjOn (put A v i) A:=by
  intro x X y Y E
  have B:Sums.row A v i x=Sums.row A v i y:=by
    have H:=congrArg (Sums.row A v i) E
    rw [put,put,D.row,D.row] at H
    exact H
  have J:=congrArg (fun z:Word p k=>(z i).val) E
  change (put A v i x i).val=(put A v i y i).val at J
  rw [D.index,D.index,B] at J
  have T:x i=y i:=idx_injective (B ▸ (presentAt (A:=A) X v i)) (presentAt Y _ _) J
  have M:=congrArg (fun z=>atDigit v i z (x i)) E
  change atDigit v i (put A v i x) (x i)=atDigit v i (put A v i y) (x i) at M
  rw [put,put,D.repeatAt,D.repeatAt,same,T,same] at M
  exact M

theorem Axis.card (D:Axis v i) (A:Finset (Word p k)):(pack A v i).card=A.card:=
  card_image_of_injOn (D.inj A)

theorem Axis.down (D:Axis v i) (A:Finset (Word p k)) (x:Word p k):
    number (put A v i x)≤number x:=by
  rcases (idx_le (Sums.row A v i x) (x i)).lt_or_eq with L|L
  · exact (D.less x (α:=(idx (Sums.row A v i x) (x i):ZMod p))
      (by rwa [ZMod.val_natCast_of_lt (L.trans (x i).val_lt)])).le
  simp [put,L,same]

theorem Axis.mass (D:Axis v i) (A:Finset (Word p k)):
    Sums.mass (pack A v i)≤Sums.mass A:=by
  rw [Sums.mass,pack,sum_image (D.inj A)]
  exact sum_le_sum fun z _=>D.down A z

theorem reduce (X:x∈A) (Y:y∉A) (L:number y<number x):
    ∃v:Word p k,∃i:Fin k,Axis v i ∧ mass (pack A v i)<mass A:=by
  obtain ⟨v,i,D,H,T⟩:=direction L
  refine ⟨v,i,D,?_⟩
  rw [mass,pack,sum_image (D.inj A),mass]
  apply sum_lt_sum (fun z _=>D.down A z)
  have V:y i∉row A v i x:=by rwa [mem_row,T]
  have Q:=idx_less V H
  exact ⟨x,X,D.less x (α:=(idx (row A v i x) (x i):ZMod p))
    (by rwa [ZMod.val_natCast_of_lt (Q.trans (x i).val_lt)])⟩

#print axioms reduce

end Torus.Compression.Sums
