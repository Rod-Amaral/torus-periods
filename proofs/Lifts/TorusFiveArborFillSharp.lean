import TorusFiveArborFillSheets
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


open Box Box.Cycle Box.Cycle.Pattern

variable {i j:ι}

theorem Thin.diff (H:Thin m f V) (E:Edge m f i j) (I:i∈V) : j∉V :=by
  obtain ⟨N,t,c,A,B⟩:=E
  intro J
  have K:Local m (fun y=>t*y+c):=fun _ _ _ _ X=>(X.mul_left _).add_right _
  exact N (card_le_one.mp (H _ K) _ (mem_filter.mpr ⟨I,A⟩) _ (mem_filter.mpr ⟨J,B⟩))

theorem opposite {S:Finset ι} (H:Thin m f S) (B:Thin m f (V \ S)) (E:Edge m f i j)
    (I:i∈V) (J:j∈V) : i∈S ↔ j∉S:=by
  refine ⟨H.diff E,?_⟩
  intro Z
  by_contra G
  exact B.diff E (mem_sdiff.mpr ⟨I,G⟩) (mem_sdiff.mpr ⟨J,Z⟩)

theorem pentagon [Fintype ι] (J:Pentagon m f) (D:5≤b) (M:b≤Fintype.card ι) :
    ∃V:Finset ι,V.card=b ∧ ¬Pair m f V :=by
  obtain ⟨i,j,l,x,y,A,B,C,F,G⟩:=J
  have K:({i,j,l,x,y}:Finset ι).card≤b:=by
    have H:=card_insert_le i ({j,l,x,y}:Finset ι)
    have U:=card_insert_le j ({l,x,y}:Finset ι)
    have W:=card_insert_le l ({x,y}:Finset ι)
    have Z:=card_insert_le x ({y}:Finset ι)
    rw [card_singleton] at Z
    omega
  obtain ⟨V,Y,_,R⟩:=exists_subsuperset_card_eq (subset_univ _) K (by rwa [card_univ])
  refine ⟨V,R,?_⟩
  rintro ⟨S,_,H,P⟩
  simp only [insert_subset_iff,singleton_subset_iff] at Y
  obtain ⟨I,J,L,X,U⟩:=Y
  have T:=opposite H P A I J
  rw [opposite H P B J L,opposite H P C L X,opposite H P F X U,opposite H P G U I] at T
  tauto

def Splits (m d:ℕ) :=
  ∀(α:Type) (f:α→Point) (n:ℕ),0<n → Cap m n f →
    ∀V:Finset α,V.card+d=2*m → Pair m f V

theorem pair_actual (hm:0<m) (D:Margin m d) (F:m.primeFactors.card≤2)
    (H:Cap m n f) (J:2*m≤V.card+d):Pair m f V:=by
  apply pair hm D F
  have K:Cap m n (fun i:V=>f i):=fun i j l ij il jl=>H _ _ _
    (Subtype.val_injective.ne ij) (Subtype.val_injective.ne il) (Subtype.val_injective.ne jl)
  have L:=Near.fromCap hm K
  refine ⟨?_,by rw [mul_comm m];exact J⟩
  intro t c
  apply le_trans _ (L t c)
  rw [pick]
  simp only [card_filter]
  rw [←sum_attach]
  rfl

theorem classify (hm:0<m) (D:Margin m d) (J:d+5≤2*m) :
    Splits m d ↔ m.primeFactors.card≤2 :=by
  constructor
  · intro K
    by_contra! R
    have L:m≤2^(m.log2+1):=Nat.le_of_lt ((Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _))
    obtain ⟨ι,I,f,E,T,P,_⟩:=counterexample R L
    obtain ⟨V,W,G⟩:=pentagon P (b:=2*m-d) (by omega) (by omega)
    exact G (K ι f _ (Nat.pow_pos hm) T V (by omega))
  exact fun F _ _ _ _ H _ Q=>pair_actual hm D F H Q.ge

end Torus.Projection.Energy.Fill
