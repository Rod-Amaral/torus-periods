import TorusFiveArborOffsetLate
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

theorem Three.outer {k:ℕ} (P:Three p N h F₀ G E I J K δ) (Q:N=a+k) (H:a≤h)
    (Y:Track p a F₀ G J 0 c₀) (Z:Track p a F₀ G K 0 c₀):
    Fit p k (units p h I.card) J.card K.card:=by
  induction k generalizing a c₀ J K with
  | zero=>
    rw [add_zero] at Q
    subst a
    exact P.late H Y Z
  | succ k ih=>
    rcases H.lt_or_eq with H|rfl
    · by_cases T:0<units p h I.card ∧ 0<J.card ∧ 0<K.card
      · let A:ZMod p→ℕ:=fun x=>if x=0 then units p h I.card else 0
        let B:=tag p a F₀ G 0 c₀
        let C:ι→ZMod p:=fun z=>-B z
        have D (x:ZMod p):A x≤p^k:=by
          unfold A
          split
          · exact pre (a:=a+1) (by omega) P.clear P.pos H P.fst P.snd
              (card_pos.mp T.2.1) P.low P.mid
          exact Nat.zero_le _
        have M (x:ZMod p):Track p (a+1) F₀ G (sliceAt J B x) 0 (c₀+(p:ℤ)^a*x.val):=
          pushAt Y (fun _ R=>(mem_filter.mp R).2)
        have R (x:ZMod p):Track p (a+1) F₀ G (sliceAt K C x) 0 (c₀+(p:ℤ)^a*(-x).val):=by
          apply pushAt Z
          intro z L
          simp [C,B,←(mem_filter.mp L).2]
        have W:=card_pos.mp (units_pos.mp T.1)
        have V:Fit p (k+1) (∑x,A x) (∑y,(sliceAt J B y).card) (∑z,(sliceAt K C z).card):=by
          apply Sums.merge D
          · intro y
            exact up (by omega) P.clear (by omega) H P.fst (piece_of.trans P.snd)
              W P.low (fun _ U=>P.mid _ (piece_of U)) (M y)
          · intro z
            exact up (by omega) P.clear (by omega) H P.fst (piece_of.trans P.thd)
              W P.low (fun _ U=>P.top _ (piece_of U)) (R z)
          intro x y z L
          by_cases X:x=0
          · subst x
            have N:y= -z:=by linear_combination L
            have R₁:=R z
            rw [←N] at R₁
            simpa only [A,ite_true] using ih (P.subset le_rfl piece_of piece_of)
              (by omega) H (M y) R₁
          exact Sums.empty (by simp [A,X])
        simpa [mass,A] using V
      exact Sums.empty T
    exact P.inner (a:=0) (by omega) (origin _ _ _ _ _) (by rw [zero_add];exact Y)
      (by rw [zero_add];exact Z)

theorem Three.round (P:Three p N h F₀ G E I J K δ)
    (U:I.Nonempty) (V:J.Nonempty) (W:K.Nonempty):
    Rounded p N (units p h I.card) J.card K.card:=
  (fit_iff (units_pos.mpr (card_pos.mpr U)) (card_pos.mpr V) (card_pos.mpr W)).mp
    (P.outer (by omega) (Nat.zero_le h) (origin _ _ _ 0 0) (origin _ _ _ 0 0))

#print axioms Three.round

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
