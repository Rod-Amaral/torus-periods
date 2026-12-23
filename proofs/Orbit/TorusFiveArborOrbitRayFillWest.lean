import TorusFiveArborOrbitRayFillClear
namespace Torus.Duplex.Fill
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}

variable {s t₁:Site q c r} {o:Out q c r} {d₀ d₁:Tail q}


set_option maxHeartbeats 1400000

noncomputable def chip {α:Type} [Fintype α] (e:Fin c) (d:α):ℕ:=
  (Fintype.equivFin (Fin c×α) (e,d)).val

theorem chip_lt {α:Type} [Fintype α] (e:Fin c) (d:α):
    chip e d<c*Fintype.card α:=by
  simpa only [chip,Fintype.card_prod,Fintype.card_fin] using
    (Fintype.equivFin (Fin c×α) (e,d)).isLt

theorem chip_inj {α:Type} [Fintype α] {d f:α} (H:chip e d=chip h f):
    e=h ∧ d=f:=by
  exact Prod.mk.inj ((Fintype.equivFin (Fin c×α)).injective (Fin.ext H))

omit [Scheme q] in
theorem chip_rest (e:Fin c) (d:Tail q):chip e d<q*c:=by
  have H:=chip_lt e d
  rw [tail_size,mul_comm] at H
  exact H.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le ..))

theorem chip_calm (e:Fin c) (d:Quiet q):chip e d<q*c:=by
  have H:=chip_lt e d
  rw [quiet_size,mul_comm] at H
  exact H.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le ..))

noncomputable def paint (a:ℕ):Tone q c 0→ℕ
  | .solid l _=>Fin.elim0 l
  | .focus e x=>2*e.val+2^a*x.val
  | .rest e d=>2*(c+chip e d)
  | .calm e d=>2*chip e d+1


omit [Scheme q] in
theorem low_bound (H:4*(q*c)≤2^a) (e:Fin c):2*e.val<2^a:=by
  have Y:=Nat.le_mul_of_pos_left c (Fact.out:q.Prime).pos
  omega

theorem paint_lt (H:4*(q*c)≤2^a) (t:Tone q c 0):paint a t<2^(a+width q):=by
  have Y:=Nat.le_mul_of_pos_left c (Fact.out:q.Prime).pos
  have V:2^a≤2^(a+width q):=Nat.pow_le_pow_right (by decide) (by omega)
  cases t with
  | solid l _=>exact Fin.elim0 l
  | focus e x=>
    have J:=Nat.mul_le_mul_left (2^a) (show x.val+1≤2^(width q) from x.isLt)
    rw [mul_add,mul_one] at J
    have :=low_bound H e
    rw [paint,pow_add]
    omega
  | rest e d=>have :=chip_rest e d;rw [paint];omega
  | calm e d=>have :=chip_calm e d;rw [paint];omega

theorem paint_even (H:4*(q*c)≤2^a) (e:Fin c) (x:C q):paint (q:=q) a (.focus e x)%2=0:=by
  cases a with
  | zero=>
    have :=Nat.le_mul_of_pos_left c (Fact.out:q.Prime).pos
    have :=e.isLt
    rw [pow_zero] at H
    omega
  | succ a=>simp [paint,pow_succ,mul_assoc,Nat.mul_mod]


omit [Scheme q] [Fact q.Prime] in
theorem distinct {m r s u v:ℕ} (R:r<m) (S:s<m) (E:r+m*u=s+m*v):r=s ∧ u=v:=by
  have Q:r=s:=by
    have H:=congrArg (·%m) E
    simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt R,Nat.mod_eq_of_lt S] using H
  subst s
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel E)⟩

theorem paint_inj (H:4*(q*c)≤2^a):Function.Injective (paint (q:=q) (c:=c) a):=by
  have Y:=Nat.le_mul_of_pos_left c (Fact.out:q.Prime).pos
  intro t s Q
  cases t <;> cases s
  all_goals try exact Fin.elim0 (by assumption)
  all_goals simp only [paint] at Q
  all_goals try omega
  all_goals try
    rename_i e d h f
    have :=chip_inj (e:=e) (h:=h) (d:=d) (f:=f) (by omega)
    rw [this.1,this.2]
  all_goals try
    rename_i e d h x
    first | have :=chip_rest e d | have :=chip_calm e d
    by_cases V:x.val=0
    · rw [V,mul_zero] at Q;omega
    have :=Nat.le_mul_of_pos_right (2^a) (show 0<x.val by omega)
    omega
  all_goals try
    rename_i e x h d
    first | have :=chip_rest h d | have :=chip_calm h d
    by_cases V:x.val=0
    · rw [V,mul_zero] at Q;omega
    have :=Nat.le_mul_of_pos_right (2^a) (show 0<x.val by omega)
    omega
  rename_i e x h y
  obtain ⟨P,Q⟩:=distinct (low_bound H e) (low_bound H h) Q
  rw [show e=h by omega,Fin.ext Q]

end Torus.Duplex.Fill
