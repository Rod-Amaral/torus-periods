import TorusFiveArborRectRaise
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

theorem simple {F:Play 1→Play 1→ℤ} (H:Span 1 1 F) (P:Positive F):Made 1 1 F:=by
  let x:=fixed 1 0
  have B:F=(fun _ _=>F x x):=by
    funext u v
    clear P
    induction H with
    | zero=>rfl
    | unit A B=>simp only [atom,single_one]
    | add _ _ h g=>dsimp;rw [h,g]
    | sub _ _ h g=>dsimp;rw [h,g]
  have K:=Made.constant (by decide:0<1) (by decide:0<1) (F x x).toNat
  rw [Int.toNat_of_nonneg (P _ _)] at K
  exact B.symm ▸ K

theorem single_factor (hp:p.Prime) {F:Play (p^a)→Play 1→ℤ}
    (H:Span (p^a) 1 F) (P:Positive F):Made (p^a) 1 F:=by
  induction a with
  | zero=>rw [pow_zero] at *;exact simple H P
  | succ a ih=>
    revert F
    rw [pow_succ']
    intro F H P
    obtain ⟨u,K⟩:=best P
    exact (no_loss (root_power hp a) H K).solve (Nat.pow_pos hp.pos) H P
      (fun _ T A _=>ih T A)

theorem slice_supply (hq:q.Prime) {F:Play m→Play (q^b)→ℤ}
    (H:Span m (q^b) F) (P:Positive F) (u:Play m):Made 1 (q^b) (Slice F u):=by
  have S:Span 1 (q^b) (Slice F u):=H.restrict (by decide) u
  have T:Positive (fun v x=>Slice F u x v):=fun _ _=>P _ _
  exact (single_factor hq S.swap T).swap

def Solved (m n:ℕ) (d:ℤ):Prop:=
  ∀D:Play m→Play n→ℤ,Span m n D → Positive D → mass D≤d → Made m n D

theorem Solved.swap {b:ℤ} (H:Solved m n b):Solved n m b:=by
  intro F T L N
  exact (H _ T.swap (fun _ _=>L _ _) (by rwa [mass_swap])).swap

theorem Solved.step {e:ℤ} (hp:p.Prime) (hq:q.Prime) (J:Solved (p^a) (q^b) e)
    (Y:e<2*(↑(p*p^a:ℕ):ℤ)) (T:e+2<↑(p*p^a:ℕ)+(q:ℤ)):
    Solved (p*p^a) (q^b) e:=by
  intro F H P K
  have G:Room (q^b) (q-1):=by
    intro l L W
    rw [(Nat.prime_dvd_prime_iff_eq L hq).mp (L.dvd_of_dvd_pow W)]
    have:=hq.pos
    omega
  obtain ⟨u,j,A⟩:=has_anchor (root_power hp a) H P (by have:=hp.pos;positivity)
    (Nat.pow_pos hq.pos) G hq.pos (K.trans_lt Y) (by omega) (slice_supply hq H P)
  exact A.solve (Nat.pow_pos hp.pos) H P (fun D S V B=>J D S V (B.trans K))

end Rect

end Torus.Projection.Energy.Fill
