import TorusFiveWingNormalize
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {R:K→ℕ}

theorem records.recover {a b n:ℕ} (T:records a b x y n) (H:LegalRows R M)
    (Q:layout R a b) (P:within M x y):record M x y∈forms n:=by
  obtain ⟨i,U,V,W⟩:=Q
  obtain ⟨v,_,D⟩:=exists_max_image univ (M i) univ_nonempty
  have B:LegalRows R (shiftCols M v):=fun j=>registered_shift (H j) v
  have L (j:K):encode (shiftCols M v j)∈available (R j):=contains (B j)
  have L0:=L i
  have L1:=L (i+1)
  have L2:=L (i-1)
  rw [U] at L0
  rw [V] at L1
  rw [W] at L2
  have A:shiftCols M v i 1≤shiftCols M v i 0:=by
    unfold shiftCols;rw [zero_add];exact D _ (mem_univ _)
  have C:shiftCols M v i 2≤shiftCols M v i 0:=by
    unfold shiftCols;rw [zero_add];exact D _ (mem_univ _)
  have G:=T _ L0 A C _ L1 _ L2
  rw [in_order,row_shift,col_shift] at G
  exact G (cyclic (P.cols v) i)

def matchesKey (k a b:ℕ):Prop :=
  ∀r s t:Fin 8,key r s t=k → layout (triple r s t) a b
instance (k a b:ℕ):Decidable (matchesKey k a b):=by unfold matchesKey;infer_instance
theorem layout777 : matchesKey 777 7 7:=by decide +kernel
theorem layout566 : matchesKey 566 5 6:=by decide +kernel
theorem layout33 : matchesKey 33 0 3:=by decide +kernel
theorem layout113 : matchesKey 113 3 1:=by decide +kernel
theorem layout1 : matchesKey 1 1 0:=by decide +kernel

theorem matchesKey.recover {k a b:ℕ} (T:matchesKey k a b)
    (H:LegalRows R M) (P:classOf R=k):layout R a b:=by
  have J:=T ⟨_,H.small 0⟩ ⟨_,H.small 1⟩ ⟨_,H.small 2⟩ P
  change layout (row (encode R)) a b at J
  rwa [decode] at J

#print axioms records.recover

end Torus.Pencil.Fuse.Wing
