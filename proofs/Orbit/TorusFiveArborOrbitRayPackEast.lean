import TorusFiveArborOrbitRayPackFinal
namespace Torus.Duplex.Pack
open Digits Ovals Mix Finset
open Fill (Scheme B C Sync width fixed mark Tail Quiet live tip colour bits low)
open scoped Classical
variable {a b d c r s m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Bank c} {l:Fin r} {i j k:Node q c r s}


noncomputable def idx (e:Bank c):Fin (2*c):=
  Fintype.equivOfCardEq (by simp [Bank,B,mul_comm]) e

theorem idx_inj:Function.Injective (idx (c:=c)):=by
  intro i j H
  exact (Fintype.equivOfCardEq (show Fintype.card (Bank c)=Fintype.card (Fin (2*c)) by
    simp [Bank,B,mul_comm])).injective H

structure East (q c r s b:ℕ) [Fact q.Prime] where
  fit:2*c≤q^b
  back:Out r s ↪ Fin (q^b-2*c) × ZMod q

omit [Scheme q] in
theorem east_room (H:r+2*s+q*(2*c)≤q^(b+1)):Nonempty (East q c r s b):=by
  rw [pow_succ] at H
  have P:=(Fact.out:q.Prime).pos
  have K:2*c≤q^b:=by
    apply Nat.le_of_mul_le_mul_left _ P
    rw [mul_comm (q^b) q] at H
    omega
  obtain ⟨f⟩:Nonempty (Out r s ↪ Fin (q^b-2*c) × ZMod q):=by
    apply Function.Embedding.nonempty_of_card_le
    simp [ZMod.card,exits]
    rw [Nat.sub_mul (q^b),mul_comm (2*c) q]
    omega
  exact ⟨⟨K,f⟩⟩

variable (E:East q c r s b)

noncomputable def East.low:Site q c r s→Fin (q^b)
  | .inside e _=>⟨(idx e).val,(idx e).isLt.trans_le E.fit⟩
  | .outside o=>⟨2*c+(E.back o).1.val,by have :=(E.back o).1.isLt;omega⟩

def East.high:Site q c r s→ZMod q
  | .inside _ d=>d
  | .outside o=>(E.back o).2

noncomputable def East.slot (s:Site q c r s):Fin (q^(b+1)):=
  ⟨(E.low s).val+q^b*(E.high s).val,by
    have H:=Nat.mul_le_mul_left (q^b) (show (E.high s).val+1≤q from ZMod.val_lt _)
    rw [mul_add,mul_one] at H
    rw [pow_succ]
    have :=(E.low s).isLt
    omega⟩

omit [Scheme q] in
theorem East.zone (E:East q c r s b) (e:Bank c) (s:Site q c r s):
    area s=some e ↔ (E.low s).val=(idx e).val:=by
  cases s with
  | inside h d=>simp [area,East.low,←Fin.ext_iff,idx_inj.eq_iff]
  | outside o=>simp [area,East.low];omega

omit [Scheme q] in
theorem East.both (E:East q c r s b) {z t₁:Site q c r s} (L:E.low z=E.low t₁)
    (H:E.high z=E.high t₁):z=t₁:=by
  have K:=congrArg Fin.val L
  cases z <;> cases t₁ <;> simp [East.low,East.high] at H K ⊢
  · exact ⟨idx_inj (Fin.ext K),H⟩
  · omega
  · omega
  exact E.back.injective (Prod.ext (Fin.ext K) H)

omit [Scheme q] in
theorem East.inj (E:East q c r s b):Function.Injective E.slot:=by
  intro s t H
  have L:=congrArg Fin.val H
  simp only [East.slot] at L
  have P:E.high s=E.high t:=by
    apply ZMod.val_injective
    have A:=(E.low s).isLt
    have B:=(E.low t).isLt
    rcases lt_trichotomy (E.high s).val (E.high t).val with I|I|I
    · have R:=Nat.mul_le_mul_left (q^b) (show (E.high s).val+1≤(E.high t).val from I)
      rw [mul_add,mul_one] at R
      omega
    · exact I
    have R:=Nat.mul_le_mul_left (q^b) (show (E.high t).val+1≤(E.high s).val from I)
    rw [mul_add,mul_one] at R
    omega
  rw [P] at L
  exact E.both (Fin.ext (Nat.add_right_cancel L)) P

end Torus.Duplex.Pack
