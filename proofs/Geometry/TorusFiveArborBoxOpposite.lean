import TorusFiveArborBoxSide
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

structure Pairing (r:ℕ) (f:ι→Point) (V:Finset ι):Prop where
  size : AffineTest r 2 f V
  sep : Separates r f V

variable {l:ι} {u:ℤ→ℤ}

theorem Pairing.sides (hr:1<r) (A:Pairing r f V) (I:i∈V):
    Sheet r f (V.filter (fun j=>¬Apart r f i j)) ∧
    Sheet r f (V.filter (fun j=>Apart r f i j)):=by
  have N:0<r:=by omega
  obtain ⟨W,Y,T,U⟩:=one N A.size A.sep I
  have B:Sheet r f W:=(all_choices N).mp U
  have C:Sheet r f (V \ W):=(all_choices N).mp (peel (k:=1) A.size Y U)
  have E (j) (J:j∈V):¬Apart r f i j ↔ j∈W:=by
    refine ⟨fun h=>Classical.byContradiction fun K=>?_,B.common hr T⟩
    exact h (apart_sheets N A.size A.sep I sdiff_subset C
      (fun Z=>(mem_sdiff.mp Z).2 T) (mem_sdiff.mpr ⟨J,K⟩))
  have L:V.filter (fun j=>¬Apart r f i j)=W:=by
    ext x;rw [mem_filter]
    exact ⟨fun h=>(E x h.1).mp h.2,fun h=>⟨Y h,(E x (Y h)).mpr h⟩⟩
  have K:V.filter (fun j=>Apart r f i j)=V \ W:=by
    ext x;rw [mem_filter,mem_sdiff]
    apply and_congr_right
    intro X
    rw [←E x X,not_not]
  rwa [L,K,and_iff_left C]

theorem Pairing.opposite (hr:1<r) (A:Pairing r f V) (I:i∈V) (J:j∈V) (L:l∈V)
    (Q:Apart r f i j):¬Apart r f i l ↔ Apart r f j l:=by
  obtain ⟨B,C⟩:=A.sides hr I
  have X:j∈V.filter (fun x=>Apart r f i x):=mem_filter.mpr ⟨J,Q⟩
  refine ⟨fun Z=>apart_sheets (by omega) A.size A.sep J
    (filter_subset _ _) B (fun P=>(mem_filter.mp P).2 Q) (mem_filter.mpr ⟨L,Z⟩),?_⟩
  intro E F
  exact C.common hr X (mem_filter.mpr ⟨L,F⟩) E

theorem Pairing.labels (hr:1<r) (A:Pairing r f V) (U:Local r u)
    (I:i∈pick r u f V) (J:j∈pick r u f V) (ne:i≠j):Apart r f i j:=
  fun p P e=>ne ((A.sep p P).every (by omega) U I J e)

#print axioms Pairing.opposite

end Box

end Torus.Projection
