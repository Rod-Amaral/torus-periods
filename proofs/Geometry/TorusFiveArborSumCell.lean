import TorusFiveArborSumWeighted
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

def On (p k:ℕ) (F G:ι→ℤ) (i:ι) (t c:ℤ):Prop:=
  G i≡t*F i+c [ZMOD (p:ℤ)^k]

def Clear (p k:ℕ) (F G:ι→ℤ) (E:Finset ι):Prop:=
  ∀i∈E,∀j∈E,∀l∈E,i≠j → i≠l → j≠l → ∀t c:ℤ,
    On p k F G i t c → On p k F G j t c → On p k F G l t c → False

def Fixed (F:ι→ℤ) (I:Finset ι) (α:ZMod p):Prop:=∀i∈I,(F i:ZMod p)=α

def cell (G:ι→ℤ) (I:Finset ι) (μ x:ZMod p):Finset ι:=
  I.filter fun i=>μ*(G i:ZMod p)=x

theorem Fixed.cell (H:Fixed F₀ I α) (G:ι→ℤ) (μ x:ZMod p):
    Fixed F₀ (Fan.cell G I μ x) α:=fun _ K=>H _ (mem_filter.mp K).1

theorem different (A:Fixed F₀ I α) (B:Fixed F₀ J β)
    (N:α≠β) (X:i∈I) (Y:j∈J):i≠j:=fun L=>N ((A i X).symm.trans
      ((congrArg (fun w:ι=>(F₀ w:ZMod p)) L).trans (B j Y)))

theorem Fixed.free (A:Fixed F₀ I α) (B:Fixed F₀ J β) (N:α≠β) (X:i∈I) (Y:j∈J):
    ¬(p:ℤ)∣F₀ j-F₀ i:=by
  intro L
  have K:((F₀ j:ZMod p))=F₀ i:=by
    rw [ZMod.intCast_eq_intCast_iff]
    exact Int.modEq_iff_dvd.mpr (by rw [←neg_sub];exact dvd_neg.mpr L)
  rw [A _ X,B _ Y] at K
  exact N K.symm

omit [Fact p.Prime] in
theorem step (L:On p 1 F₀ G i t₀ c₀)
    (K:On p k F₀ (fun i=>(G i-(t₀*F₀ i+c₀))/p) i W Z):
    On p (k+1) F₀ G i (t₀+p*W) (c₀+p*Z):=by
  have P:(p:ℤ)∣G i-(t₀*F₀ i+c₀):=by
    simpa only [pow_one] using Int.modEq_iff_dvd.mp (Int.ModEq.symm L)
  unfold On at *
  dsimp only at K
  have U:=K.mul_left' (c:=(p:ℤ))
  rw [Int.mul_ediv_cancel' P] at U
  rw [pow_succ']
  have B:=U.add_right (t₀*F₀ i+c₀)
  rw [sub_add_cancel] at B
  convert B using 1
  ring

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
