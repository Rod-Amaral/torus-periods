import TorusFiveArborFillDetermine
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


open Box Box.Cycle Box.Cycle.Pattern

theorem cap_bound (hm:0<m) (H:Cap m n f) : Bound m 2 f V:=by
  have K:Cap m n (fun i:V=>f i):=fun i j l ij il jl=>H _ _ _
    (Subtype.val_injective.ne ij) (Subtype.val_injective.ne il) (Subtype.val_injective.ne jl)
  have L:=Near.fromCap hm K
  intro t c
  apply le_trans _ (L t c)
  rw [pick]
  simp only [card_filter]
  rw [←sum_attach]
  rfl

theorem cap_complete (hm:0<m) (D:Two m d) (H:Cap m n f) (J:V.card+d=2*m) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧ Supplied m 2 f V g U :=by
  rw [mul_comm 2] at J
  exact (D.works hm).complete hm ⟨cap_bound hm H,J.ge⟩ J

theorem cap_pair (hm:0<m) (D:Two m d) (F:m.primeFactors.card≤2)
    (H:Cap m n f) (J:2*m≤V.card+d):Pair m f V:=by
  apply Sheets.pair hm
  exact (D.works hm).layers hm F _ _ _ ⟨cap_bound hm H,by rwa [mul_comm m]⟩

theorem cap_classification (hm:0<m) (D:Two m d) (J:d+5≤2*m) :
    Splits m d ↔ m.primeFactors.card≤2:=by
  constructor
  · intro K
    by_contra! R
    have L:m≤2^(m.log2+1):=Nat.le_of_lt ((Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _))
    obtain ⟨ι,I,f,E,T,P,_⟩:=counterexample R L
    obtain ⟨V,W,G⟩:=pentagon P (b:=2*m-d) (by omega) (by omega)
    exact G (K ι f _ (Nat.pow_pos hm) T V (by omega))
  exact fun F _ _ _ _ H _ Q=>cap_pair hm D F H Q.ge

open Transversal Strips

theorem torus [Fintype ι] {s:ℕ} (hm:0<m) (hr:0<r)
    (co:(r*s).Coprime (m*n)) (cap:Cap (r*m) (s*n) f)
    (size:Fintype.card ι+d=m*tau r s) (D:Many m d) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧ Supplied m (tau r s) f univ g U :=by
  let _:NeZero m:=⟨hm.ne'⟩
  have B:=ofAtMost (projectionBound hr co cap)
  rw [←card_univ] at size
  exact (D.works hm _).complete hm ⟨B,size.ge⟩ size

end Torus.Projection.Energy.Fill
