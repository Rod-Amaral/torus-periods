import TorusFiveArborLayersPivot
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

theorem last (hp:p.Prime) (hq:q.Prime) {D:Play (p*p^a)→Play (q^b)→ℤ}
    (H:Span (p*p^a) (q^b) D) (P:Positive D)
    (L:mass D<↑(p*p^a:ℕ)) (W:Spaced (p*p^a) (q^b) p 1 F G V)
    {T:Play (q^b)→ℤ} (E:∀u v,D u v=T v-tally (p*p^a) (q^b) F G V u v):
    Made (p*p^a) (q^b) D:=by
  let R:=root_power hp a
  obtain ⟨X,Y⟩:=clean hq (Nat.mul_pos hp.pos (Nat.pow_pos hp.pos)) H P L
  have K:=pivot R P Y
  apply K.restore H
  intro i _ l Q
  apply deficit_one hp hq (T:=tally (p*p^a) (q^b) F G (group p F V i) X)
    (H.branch R (Nat.pow_pos hp.pos) X i 0 Q) (K.branch P i l) _ (fun v=>W.one hp.pos X v i)
  have A:=form R i Q E Y
  simp only [A,sub_sub_cancel]
  exact collected _ _ _ _ _

theorem solve (hp:p.Prime) (hq:q.Prime) (ha:0<a)
    {D:Play (p^(a+h))→Play (q^b)→ℤ}
    (H:Span (p^(a+h)) (q^b) D) (P:Positive D)
    (L:mass D<↑(p^a:ℕ)) (W:Spaced (p^(a+h)) (q^b) p (h+1) F G V)
    {T:Play (q^b)→ℤ} (E:∀u v,D u v=T v-tally (p^(a+h)) (q^b) F G V u v):
    Made (p^(a+h)) (q^b) D:=by
  induction h generalizing V F T with
  | zero=>
    obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
    revert D W T
    rw [Nat.add_zero,pow_succ']
    intro T D H P L W E
    exact last hp hq H P L W E
  | succ h ih=>
    revert D W T
    rw [←Nat.add_assoc a h 1,pow_succ' p (a+h)]
    intro D H P L W T E
    have M:=Nat.pow_pos hp.pos (n:=a+h)
    have J:p^a≤p*p^(a+h):=by
      rw [←pow_succ']
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have B:mass D<↑(p*p^(a+h):ℕ):=L.trans_le (Int.ofNat_le.mpr J)
    obtain ⟨X,Y⟩:=clean hq (Nat.mul_pos hp.pos M) H P B
    let R:=root_power hp (a+h)
    have K:=pivot R P Y
    apply K.restore H
    intro i I l Q
    exact ih (H.branch R M X i 0 Q) (K.branch P i l) ((K.cost P H I Q).trans_lt L)
      (W.lower R i Q) (form R i Q E Y)

end Layers


end Rect

end Torus.Projection.Energy.Fill
