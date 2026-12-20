import TorusFiveBinaryCover
import TorusFiveBinaryNorm

/-! Transporting each group into one common system of projective coordinates. -/
namespace Torus.BinaryCases.Seven
open Finset
variable {f : F}

abbrev O : XY 2 := (0,0)
abbrev proj (f : F) (i : I) := xy 7 (f i)

structure Basis (f : F) where
  cap : Cap 14 14 f
  a : I
  b : I
  c : I
  d : I
  ha : a ∈ cell f O
  hb : b ∈ cell f O
  hc : c ∈ cell f O
  hd : d ∈ cell f O
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

theorem basis_exists (cap : Cap 14 14 f) : Nonempty (Basis f) := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd⟩ := four cap O
  exact ⟨⟨cap,a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩⟩

namespace Basis
variable (B : Basis f) {i j k : I} {R S : XY 2}

theorem distinct {g : F} {u v : I} (ne : R ≠ S) (hu : u ∈ cell g R)
    (hv : v ∈ cell g S) : u ≠ v := by
  rintro rfl
  exact disjoint_left.mp (single ne) hu hv

include B in
theorem three (hi : i ∈ cell f R) (hj : j ∈ cell f R) (hk : k ∈ cell f S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    det (proj f i) (proj f j) (proj f k) ≠ 0 :=
  two_groups (p:=7) (by decide) (by decide) B.cap (mem_union_left _ hi)
    (mem_union_left _ hj) (mem_union_right _ hk) ij ik jk

theorem frame : Frame (proj f B.a) (proj f B.b) (proj f B.c) (proj f B.d) :=
  ⟨B.three B.ha B.hb B.hc B.ab B.ac B.bc,
   B.three B.hd B.hb B.hc B.bd.symm B.cd.symm B.bc,
   B.three B.ha B.hd B.hc B.ad B.ac B.cd.symm,
   B.three B.ha B.hb B.hd B.ab B.ad B.bd⟩

def norm (i : I) := Seven.repr (proj f B.a) (proj f B.b) (proj f B.c) (proj f B.d) (proj f i)

include B in
theorem base_pair (ne : R ≠ O) (hi : i ∈ cell f R)
    {r t : I} (hr : r ∈ cell f O) (ht : t ∈ cell f O) (rt : r ≠ t) :
    det (proj f r) (proj f t) (proj f i) ≠ 0 :=
  B.three hr ht hi rt (distinct ne hi hr).symm (distinct ne hi ht).symm

theorem nz (ne : R ≠ O) (hi : i ∈ cell f R) :
    det (proj f i) (proj f B.b) (proj f B.c) ≠ 0 := by
  rw [cyclic]
  exact B.base_pair ne hi B.hb B.hc B.bc

theorem allowable (ne : R ≠ O) (hi : i ∈ cell f R) :
    allowed (B.norm i) := by
  apply B.frame.good (B.nz ne hi) _ (B.base_pair ne hi B.ha B.hb B.ab)
    (B.base_pair ne hi B.ha B.hd B.ad) (B.base_pair ne hi B.hb B.hd B.bd)
    (B.base_pair ne hi B.hc B.hd B.cd)
  rw [← cyclic (proj f B.c)]
  exact B.base_pair ne hi B.hc B.ha B.ac.symm

theorem compatible (ne : R ≠ O) (hi : i ∈ cell f R) (hj : j ∈ cell f R)
    (ij : i ≠ j) : edge (B.norm i) (B.norm j) := by
  have h {r : I} (hr : r ∈ cell f O) : det (proj f r) (proj f i) (proj f j) ≠ 0 := by
    rw [cyclic]
    exact B.three hi hj hr ij (distinct ne hi hr) (distinct ne hj hr)
  exact B.frame.edge_pair (B.nz ne hi) (B.nz ne hj) (h B.ha) (h B.hb) (h B.hc) (h B.hd)

theorem normalized (ne : R ≠ O) (ne' : S ≠ O) (hi : i ∈ cell f R)
    (hj : j ∈ cell f R) (hk : k ∈ cell f S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    det (B.norm i) (B.norm j) (B.norm k) ≠ 0 :=
  B.frame.arc (B.nz ne hi) (B.nz ne hj) (B.nz ne' hk) (B.three hi hj hk ij ik jk)

#print axioms allowable
#print axioms compatible
#print axioms normalized
end Basis
end Torus.BinaryCases.Seven
