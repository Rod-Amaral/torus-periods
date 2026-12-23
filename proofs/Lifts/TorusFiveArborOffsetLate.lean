import TorusFiveArborOffsetInner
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

omit [Fact p.Prime] in
theorem origin (F G:ι→ℤ) (I:Finset ι) (t c:ℤ):Track p 0 F G I t c:=by
  intro i _
  simp [On,Int.modEq_iff_dvd]

omit [Fact p.Prime] in
theorem High.through (V:High p h F₀ J) (Q:a≤h):High p a F₀ J:=
  fun _ Y=>(pow_dvd_pow _ Q).trans (V _ Y)

theorem Three.late (P:Three p N h F₀ G E I J K δ) (D:N≤h)
    (Y:Track p N F₀ G J 0 c₀) (Z:Track p N F₀ G K 0 c₀):
    Fit p 0 (units p h I.card) J.card K.card:=by
  apply Sums.empty
  rintro ⟨U,V,W⟩
  obtain ⟨i,X⟩:=card_pos.mp (units_pos.mp U)
  obtain ⟨j,B⟩:=card_pos.mp V
  obtain ⟨l,C⟩:=card_pos.mp W
  obtain ⟨t,L,T⟩:=shift (origin F₀ G I 0 c₀ _ X) (P.low _ X) N
  rw [zero_add] at T
  have K₁:j≠l:=by
    rintro rfl
    exact P.diff ((P.last _ C).symm.trans (P.zero _ B))
  have move {M:Finset ι} (Q:Track p N F₀ G M 0 c₀) (B:High p h F₀ M):
      Track p N F₀ G M t c₀:=by
    have V:Track p (0+N) F₀ G M 0 c₀:=by rwa [zero_add]
    simpa only [zero_add] using V.change (B.through D) L
  exact P.clear _ (P.fst X) _ (P.snd B) _ (P.thd C)
    ((P.low.apart P.mid P.pos).disjoint X B) ((P.low.apart P.top P.pos).disjoint X C)
    K₁ _ _ T (move Y P.mid _ B) (move Z P.top _ C)

theorem pushAt (Y:Track p a F₀ G J 0 c₀) (T:∀j∈sliceAt J F₁ ν,tag p a F₀ G 0 c₀ j=μ):
    Track p (a+1) F₀ G (sliceAt J F₁ ν) 0 (c₀+(p:ℤ)^a*μ.val):=by
  intro j J
  have U:=T _ J
  unfold tag at U
  have R:=raise (Y _ (piece_of J)) (U.trans
    (by simp : μ=↑(μ.val:ℤ)))
  simpa only [On,add_assoc] using R

theorem up (Q:N=a+k) (P:Clear p N F₀ G E) (D:0<a) (H:a≤h)
    (IE:I⊆E) (JE:J⊆E) (U:I.Nonempty) (A:Low p F₀ I) (B:High p h F₀ J)
    (Y:Track p a F₀ G J 0 c₀):J.card≤p^k:=
  highMax (a:=0) (h:=a) (by omega) P IE JE U D A (B.through H) (origin _ _ _ _ _)
    (by rw [zero_add];exact Y)

theorem pre (Q:N=a+k) (P:Clear p N F₀ G E) (D:0<h) (H:a≤h)
    (IE:I⊆E) (JE:J⊆E) (U:J.Nonempty) (A:Low p F₀ I) (B:High p h F₀ J):
    units p h I.card≤p^k:=by
  rw [units_le,←pow_add]
  exact (reserve (a:=0) (k:=N) (by omega) P IE JE U (A.apart B D)
    (origin _ _ _ 0 0) (origin _ _ _ _ _)).trans (Nat.pow_le_pow_right (prime p).pos (by omega))

#print axioms Three.late

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
