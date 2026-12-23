import TorusFiveArborAheadCore
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

structure Dense (m p l:ℕ) {I:Type} (f:I→Point) (S:Finset (XY p)) (U:Finset I) : Prop where
  anchor:Anchor S
  out : ∀ i:I, projection p f i∉S → i∈U
  many : m*(p+1)≤U.card+l

def nextLoss (m l:ℕ) := l+m*(2*l+4)
def budget (m d:ℕ) : ℕ→ℕ
  | 0=>m*loss d
  | k+1=>nextLoss m (budget m d k)
def Enough (m a p d:ℕ):=∀i:ℕ,i<a → budget m d i+2*(m*(2*budget m d i+4)) < p+1

def Fixed (f:I→Point) (U:Finset I) (z:ℤ):=∀ i∈U,∀ j∈U,(f i).2 ≡ (f j).2 [ZMOD z]

def incline (U:Finset I) (f:I→Point) (z:ℤ) (c e:M):=
  part U (fun i => base m f i - c*step m f z i) e
def beam (U:Finset I) (f:I→Point) (z:ℤ) (i:I) (c:M):=
  incline U f z c (base m f i-c*step m f z i)

variable [NeZero m] (h:Multi m n p d f) (w:Dense m p l f S U) {z:ℤ}
  (same:Fixed f U z)
include h w same

theorem Dense.hit {i:I} (ext:projection p f i∉S) (c:M) :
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
