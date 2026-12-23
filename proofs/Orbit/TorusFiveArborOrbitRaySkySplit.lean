import TorusFiveArborOrbitRaySkyBits
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

variable {i j l:Shade d} {a b:Fin k} {z z':Pool k d}

theorem apart {x y z:Pool k d} (B:n≤k+(d+1)) (X:nearZero x n) (Y:¬nearZero y n)
    (Z:nearZero z n):¬Sync x y z:=by
  intro E
  have P:x.val≡z.val [MOD 2^n]:=Nat.ModEq.trans X (Nat.ModEq.symm Z)
  have L:y.val≡z.val [MOD 2^n]:=(E ⟨n,by omega⟩).mp P
  exact Y (L.trans Z)

theorem origin (k d n:ℕ):nearZero (0:Pool k d) n:=Nat.ModEq.refl _

theorem tag_shell (k:ℕ) (i:Shade d):
    ¬Sync (tag k i) (edge k d) 0 ∧ ¬Sync 0 (edge k d) (tag k i) ∧ edge k d≠tag k i:=by
  have W:=tag_base k i
  have E:=edge_far k d
  exact ⟨apart (by omega) W E (origin _ _ _),apart (by omega) (origin _ _ _) E W,
    fun D=>E (by rw [D];exact W)⟩

theorem spare_bar (H:z∈spares k d):
    ¬Sync z (edge k d) 0 ∧ ¬Sync z 0 (edge k d):=
  ⟨fun E=>apart (by omega) (edge_first _ _) (spare_far H) (origin _ _ _) E.symm,
   fun E=>apart (by omega) (origin _ _ _) (spare_far H) (edge_first _ _) E.symm⟩

theorem far_tag (H:¬nearZero z k) (B:nearZero z' k) (i:Shade d):¬Sync z z' (tag k i):=
  fun E=>apart (by omega) B H (tag_first k i) E.symm

theorem tag_edge (i j:Shade d) (k:ℕ):¬Sync (tag k j) (edge k d) (tag k i):=
  apart (by omega) (tag_base k j) (edge_far k d) (tag_base k i)

theorem tag_same (i j l:Shade d) (k:ℕ) (D:i≠j) (E:l=i ∨ l=j):
    ¬Sync (tag k i) (tag k j) (tag k l):=by
  intro N
  rcases E with rfl|rfl
  · exact D (tag_inj k d N.zero)
  exact D (tag_inj k d N.symm.zero.symm)

theorem small_tag (i:Shade d) (H:a≠b):¬Sync (small d a) (small d b) (tag k i):=by
  have mono {x y:Fin k} (L:x.val<y.val):¬Sync (small d x) (small d y) (tag k i):=by
    have X:¬nearZero (small d x) y.val:=by
      intro E
      have W:2^x.val=0:=Nat.ModEq.eq_of_lt_of_lt E
        (Nat.pow_lt_pow_right (by decide:1<2) L) (by positivity)
      exact (Nat.ne_of_gt (show 0<2^x.val by positivity)) W
    have Y:nearZero (small d y) y.val:=dvd_rfl.modEq_zero_nat
    have Z:nearZero (tag k i) y.val:=
      Nat.ModEq.of_dvd (pow_dvd_pow _ y.isLt.le) (tag_first _ _)
    exact fun E=>apart (by omega) Y X Z E.symm
  rcases Nat.lt_or_gt_of_ne (show a.val≠b.val from fun e=>H (Fin.ext e)) with L|L
  · exact mono L
  exact fun E=>mono L E.symm

end
end Torus.Duplex.Sky
