import TorusFiveArborOrbitRayCurves

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [NeZero m]
variable {A:ZMod m→Finset (XY p)} {x y:ZMod m}

def separation (m p d:ℕ):Prop:=129*d+257≤p ∧
  ((d+8*m)+m*(2*(d+8*m)+4)≤p ∨ 129*(d+8*m)+257≤p)

omit [Fact p.Prime] [NeZero m] in
theorem separation.small (B:separation m p d):
    d+8*m+4*m≤p:=by
  rcases B.2 with J|J
  · have :=Nat.mul_le_mul_left m (show 4≤2*(d+8*m)+4 by omega)
    omega
  omega

structure Atlas (m p d:ℕ) {I:Type} (f:I→Point) (A:ZMod m→Finset (XY p)) : Prop where
  closed:∀c,OrbitRay.Closed (A c)
  many:∀c,p+1≤(A c).card+d
  maps:∀i,projection p f i∈A (base m f i)

theorem Multi.atlas (h:Multi m n p d f) (D:129*d+257≤p):
    ∃A:ZMod m→Finset (XY p),Atlas m p d f A:=by
  have E (c:M):∃S:Finset (XY p),scene p f c⊆S ∧ OrbitRay.Closed S:=by
    obtain ⟨H,V,Q₀⟩:=h.rows c
    have B:=(h.column c).1
    exact linear_fit d D _ H (by rwa [V]) (by rwa [V])
  choose A L H using E
  refine ⟨A,H,?_,fun i=>L _ (mem_image.mpr ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩,rfl⟩)⟩
  intro c
  obtain ⟨_,E₀,E₁⟩:=h.rows c
  have :=card_le_card (L c)
  omega

omit [NeZero m] [Fintype I] in
theorem Atlas.four (T:Atlas m p d f A) (D:129*d+257≤p) (V:A x≠A y):
    (A x∩A y).card≤4:=(T.closed x).four (T.closed y) (T.many x) (T.many y) D V

end Torus.Near
