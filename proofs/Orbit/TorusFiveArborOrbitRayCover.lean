import TorusFiveArborAheadMix
import TorusFiveArborOrbitRayOverlap

/- Adapted from TorusFiveArborAheadCore, TorusFiveArborAheadDense for arbitrary maximal conics. -/
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [NeZero m]
structure CoverCore (q p d:ℕ) {I:Type} [Fintype I] (f:I→Point) (S:Finset (XY p)) (V:Finset I) : Prop where
  anchor : OrbitRay.Closed S
  big : ∀ c:ZMod q, p+1≤(part V (base q f) c).card+loss d
  out : ∀ i:I, projection p f i∉S → i∈V
  link : ∀ i∈V, projection p f i∈S →
    ∃ j l:I, j≠l ∧ base q f j=base q f l ∧ projection p f j∉S ∧ projection p f l∉S ∧
      det (projection p f j) (projection p f l) (projection p f i)=0

theorem Multi.cover_slim_inter (h:Multi m n p d f) (a:OrbitRay.Closed S)
    {c:M} (ext:¬scene p f c⊆S) :
    (S∩scene p f c).card≤2*d+4 := by
  obtain ⟨b,t,v⟩ := h.rows c
  have := h.enough
  have w := (h.column c).1
  have H := a.overlap h.odd
    b (by omega) (by omega) ext
  omega

theorem Multi.cover_find_anchor (h:Multi m n p d f) (a:OrbitRay.Closed S)
    {c:M} (ext:¬scene p f c⊆S) :
    ∃ V:Finset I, CoverCore m p d f S V := by
  let X := scene p f c \ S
  obtain ⟨x,hx,out⟩ := Finset.not_subset.mp ext
  have xX : x∈X := mem_sdiff.mpr ⟨hx,out⟩
  let E := exempt S X x
  let U := univ.filter fun i => projection p f i∉E
  have eX : Arc X := by
    intro w hw y hy z hz
    exact (h.rows c).1 w (mem_sdiff.mp hw).1 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1
  have cnt : E.card ≤ 2*(3*d+5) := by
    have r := card_sdiff_add_card_inter (scene p f c) S
    rw [inter_comm] at r
    have g := h.cover_slim_inter a ext
    obtain ⟨_,u,v⟩ := h.rows c
    apply (few_exempt a.arc eX xX).trans
    unfold X
    omega
  refine ⟨U,a,fun z => h.enough_after E z cnt,?_,?_⟩
  · intro i n
    exact mem_filter.mpr ⟨mem_univ _,fun z => n (mem_filter.mp z).1⟩
  intro i hi y
  have n : dir x (projection p f i) ∉ free_rays x X :=
    fun m => (mem_filter.mp hi).2 (mem_filter.mpr ⟨y,m⟩)
  have ex : dir x (projection p f i) ∈ (X.erase x).image (dir x) :=
    Classical.byContradiction fun m => n (mem_sdiff.mpr ⟨mem_univ _,m⟩)
  obtain ⟨z,hz,eq⟩ := mem_image.mp ex
  obtain ⟨ne,mem⟩ := mem_erase.mp hz
  obtain ⟨mz,oz⟩ := mem_sdiff.mp mem
  have t : det x z (projection p f i)=0 := by rw [det_ev,eq,ev_van,mul_zero]
  obtain ⟨j,hj,hjx⟩ := mem_image.mp hx
  obtain ⟨l,hl,hlz⟩ := mem_image.mp mz
  refine ⟨j,l,?_,(mem_part.mp hj).2.trans (mem_part.mp hl).2.symm,
    hjx.symm ▸ out,hlz.symm ▸ oz,?_⟩
  · rintro rfl
    exact ne (hlz.symm.trans hjx)
  rwa [hjx,hlz]

omit [Fact p.Prime] in
theorem CoverCore.count (w:CoverCore m p d f S V) : m*(p+1)≤V.card+m*loss d := by
  have t := sum_le_sum (s:=univ) (fun c _ => w.big c)
  rw [sum_const,sum_add_distrib,total,sum_const,card_univ,ZMod.card,smul_eq_mul,smul_eq_mul] at t
  exact t

end Torus.Near

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

structure CoverDense (m p l:ℕ) {I:Type} (f:I→Point) (S:Finset (XY p)) (U:Finset I) : Prop where
  anchor:OrbitRay.Closed S
  out : ∀ i:I, projection p f i∉S → i∈U
  many : m*(p+1)≤U.card+l

variable [NeZero m] (h:Multi m n p d f) (w:CoverDense m p l f S U) {z:ℤ}
  (same:Fixed f U z)
include h w same

theorem CoverDense.hit {i:I} (ext:projection p f i∉S) (c:M) :
    ((beam U f z i c).filter fun j => projection p f j∈S).card≤2*(l)+4 := by
  let Z := beam U f z i c
  have small (e:M) := h.section (incline U f z c e) (tilt f U z same c e)
  have size := lost_multi (p:=p) U (fun j => base m f j-c*step m f z j)
    w.many (fun e => (small e).1) (base m f i-c*step m f z i)
  change p+1≤Z.card+l at size
  have g : Z.card ≤ p+1 := (small _).1
  change (Z.filter fun j => projection p f j∈S).card≤_
  by_cases t:3≤Z.card
  case neg =>
    exact (card_filter_le _ _).trans (by omega)
  obtain ⟨arc,e⟩ := (small (base m f i-c*step m f z i)).2 t
  change (Z.image (projection p f)).card=Z.card at e
  change Arc (Z.image (projection p f)) at arc
  have no:¬Z.image (projection p f) ⊆ S :=
    fun sub => ext (sub (mem_image.mpr ⟨i,mem_part.mpr ⟨w.out _ ext,rfl⟩,rfl⟩))
  have b := w.anchor.overlap h.odd
    arc (by rw [e];exact g) (by rw [e];exact t) no
  rw [e] at b
  let H := Z.filter fun j => projection p f j∈S
  have sub : H.image (projection p f) ⊆ S∩Z.image (projection p f) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hj).2,mem_image.mpr ⟨_,(mem_filter.mp hj).1,rfl⟩⟩
  have l := (card_le_card sub).trans b
  rw [card_image_of_injOn ((card_image_iff.mp e).mono (show (H:Set I)⊆Z from filter_subset _ _))] at l
  change H.card≤_
  omega

end Torus.Near
