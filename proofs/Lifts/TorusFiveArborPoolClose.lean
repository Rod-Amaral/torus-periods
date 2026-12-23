import TorusFiveArborPoolHalf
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

namespace Pool
variable {L:ι→ℤ} {T:Finset ι}

omit [Fact p.Prime] in
theorem Fits.move (H:Fits p k e E L) (D:h≤e) (x:ℤ):
    Fits p k h E (fun i=>L i-x):=by
  obtain ⟨U,V,P,Q⟩:=H
  have B {i:ι} {t c:ℤ} (T:On p k (fun i=>U i-x) V i t c):
      On p k U V i t (c-t*x):=by
    unfold On at *
    convert T using 1
    ring
  exact ⟨fun i=>U i-x,V,fun _ X _ Y _ Z ij il jl _ _ A B₁ C=>
    P _ X _ Y _ Z ij il jl _ _ (B A) (B B₁) (B C),
    fun _ X=>((Q _ X).sub_right x).of_dvd (pow_dvd_pow _ (Nat.succ_le_succ D))⟩

structure Cluster (p k e:ℕ) (E I:Finset ι) (L:ι→ℤ) (x:ℤ):Prop where
  subset:I⊆E
  large:p^k≤2*I.card+1
  fixed:∀i∈I,L i≡x [ZMOD (p:ℤ)^(e+1)]

omit [Fact p.Prime] in
theorem Cluster.nonempty (H:Cluster p k e E I L X) (M:5≤p^k):I.Nonempty:=
  card_pos.mp (by have:=H.large;omega)

omit [Fact p.Prime] in
theorem Cluster.low (H:Cluster p k e E I L X) (Q:¬X≡Y [ZMOD p]):
    Low p (fun i=>L i-Y) I:=by
  intro i S T
  apply Q
  apply ((H.fixed _ S).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero e))).symm.trans
  exact Int.modEq_iff_dvd.mpr (by rw [←neg_sub];exact dvd_neg.mpr T)

theorem Fits.close (H:Fits p k e E L) (P:Odd p) (M:5≤p^k)
    (A:I⊆E) (B:Cluster p k e E J L Y) (C:Cluster p k e E K L Z)
    (D:p^k≤I.card+1) (T:Low p (fun i=>L i-Y) I) (V:Y≡Z [ZMOD p]):
    Y≡Z [ZMOD (p:ℤ)^min k (e+1)]:=by
  by_contra W
  rw [Int.modEq_iff_dvd] at W
  obtain ⟨h,N,F⟩:=order_below W
  have S:0<h:=by
    by_contra! R
    apply F.2
    rw [show h=0 by omega,pow_one]
    exact Int.modEq_iff_dvd.mp V
  have R:Branches p h E I J K (fun i=>L i-Y) (Z-Y):=by
    refine ⟨S,F,A,B.subset,C.subset,T,?_,?_⟩
    · intro i J
      simpa only [sub_self] using (((B.fixed _ J).sub_right Y).of_dvd
        (pow_dvd_pow _ (show h+1≤e+1 by omega)))
    exact fun i J=>((C.fixed _ J).sub_right Y).of_dvd (pow_dvd_pow _ (by omega))
  have U:=(H.move (by omega:h≤e) Y).round R (card_pos.mp (by omega))
    (B.nonempty M) (C.nonempty M)
  exact (not_le_of_gt (show h<k by omega)) (Radix.long P M D B.large C.large U)

#print axioms Fits.close

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
