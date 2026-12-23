import TorusFiveArborOffsetUnits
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

def Track (p a:ℕ) (F G:ι→ℤ) (I:Finset ι) (t c:ℤ):Prop:=
  ∀i∈I,On p a F G i t c

def Apart (p:ℕ) (F:ι→ℤ) (I J:Finset ι):Prop:=
  ∀i∈I,∀j∈J,¬(p:ℤ)∣F i-F j

omit [Fact p.Prime] in
theorem Apart.flip (U:Apart p F₀ I J):Apart p F₀ J I:=by
  intro j Y i X
  rw [←neg_sub]
  exact mt dvd_neg.mp (U i X j Y)

omit [Fact p.Prime] in
theorem Apart.disjoint (U:Apart p F₀ I J) (X:i∈I) (Y:j∈J):i≠j:=by
  rintro rfl
  exact U _ X _ Y (by simp)

theorem reserve (N₀:N=a+k) (P:Clear p N F₀ G E)
    (IE:I⊆E) (JE:J⊆E) (J₁:J.Nonempty) (D:Apart p F₀ I J)
    (X:Track p a F₀ G I t₀ c₀) (Y:Track p a F₀ G J t₀ c₀):
    I.card≤p^k:=by
  obtain ⟨j,H⟩:=J₁
  have C (i:I):∃w:ZMod (p^k),
      On p N F₀ G i.val (t₀+(p:ℤ)^a*w.val) (G j-(t₀+(p:ℤ)^a*w.val)*F₀ j):=by
    obtain ⟨w,W⟩:=Rays.solve (D i i.property _ H)
      (show G i.val-G j≡(F₀ i.val-F₀ j)*t₀ [ZMOD (p:ℤ)^a] by
        rw [mul_comm,mul_sub]
        simpa only [add_sub_add_right_eq_sub] using (X i i.property).sub (Y _ H)) k
    refine ⟨w,?_⟩
    unfold On
    rw [N₀]
    have R:=W.add_right (G j)
    rw [sub_add_cancel] at R
    convert R using 1
    ring
  choose v W using C
  have inject:Function.Injective v:=by
    intro x y e
    by_contra Q
    apply P _ (IE x.property) _ (IE y.property) _ (JE H) (fun U=>Q (Subtype.ext U))
      (D.disjoint x.property H) (D.disjoint y.property H) _ _ (W x) (by rw [e];exact W y)
    simp [On]
  simpa only [Fintype.card_coe,ZMod.card] using Fintype.card_le_of_injective v inject

theorem shift (L:On p a F₀ G i t₀ c₀) (V:¬(p:ℤ)∣F₀ i) (h:ℕ):
    ∃t:ℤ,t₀≡t [ZMOD (p:ℤ)^a] ∧ On p (a+h) F₀ G i t c₀:=by
  have Q:G i-c₀≡F₀ i*t₀ [ZMOD (p:ℤ)^a]:=by
    simpa only [add_sub_cancel_right,mul_comm] using (Int.ModEq.sub_right c₀ L)
  obtain ⟨w,W⟩:=Rays.solve V Q h
  refine ⟨t₀+(p:ℤ)^a*w.val,?_,?_⟩
  · simp
  unfold On
  simpa only [sub_add_cancel,mul_comm] using W.add_right c₀

#print axioms reserve
#print axioms shift

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
