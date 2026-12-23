import TorusFiveArborOffsetReserve
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

def High (p h:ℕ) (F:ι→ℤ) (J:Finset ι):Prop:=∀i∈J,(p:ℤ)^h∣F i
def Low (p:ℕ) (F:ι→ℤ) (I:Finset ι):Prop:=∀i∈I,¬(p:ℤ)∣F i

omit [Fact p.Prime] in
theorem Low.apart (U:Low p F₀ I) (V:High p h F₀ J) (H:0<h):Apart p F₀ I J:=by
  intro i X j Y M
  exact U _ X ((dvd_sub_left (dvd_trans (dvd_pow_self _ H.ne') (V _ Y))).mp M)

omit [Fact p.Prime] in
theorem Track.change (U:Track p (a+h) F₀ G J t₀ c₀)
    (V:High p h F₀ J) (T:t₀≡W [ZMOD (p:ℤ)^a]):Track p (a+h) F₀ G J W c₀:=by
  intro j Y
  apply (U _ Y).trans
  apply Int.ModEq.add_right
  rw [Int.modEq_iff_dvd,←sub_mul,pow_add]
  exact mul_dvd_mul (Int.modEq_iff_dvd.mp T) (V _ Y)

theorem lowMax (Q:N=a+h+k) (P:Clear p N F₀ G E)
    (IE:I⊆E) (JE:J⊆E) (J₁:J.Nonempty) (H:0<h) (U:Low p F₀ I) (V:High p h F₀ J)
    (X:Track p a F₀ G I t₀ c₀) (Y:Track p (a+h) F₀ G J t₀ c₀):
    units p h I.card≤p^k:=by
  rw [units_le,←pow_add]
  exact reserve (by omega) P IE JE J₁ (U.apart V H) X
    (fun j B=>(Y j B).of_dvd (pow_dvd_pow _ (Nat.le_add_right a h)))

theorem highMax (Q:N=a+h+k) (P:Clear p N F₀ G E)
    (IE:I⊆E) (JE:J⊆E) (I₁:I.Nonempty) (H:0<h) (U:Low p F₀ I) (V:High p h F₀ J)
    (X:Track p a F₀ G I t₀ c₀) (Y:Track p (a+h) F₀ G J t₀ c₀):
    J.card≤p^k:=by
  obtain ⟨i,B⟩:=I₁
  obtain ⟨t,W,T⟩:=shift (X _ B) (U _ B) h
  have B₁:({i}:Finset ι)⊆I:=singleton_subset_iff.mpr B
  exact reserve Q P JE (B₁.trans IE) (singleton_nonempty i)
    ((Low.apart (I:={i}) (fun _ S=>U _ (B₁ S)) V H).flip)
    (Y.change V W) (fun j S=>by rwa [mem_singleton.mp S])

#print axioms highMax

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
