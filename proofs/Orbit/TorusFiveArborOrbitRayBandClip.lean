import TorusFiveArborOrbitRayBandLoss
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


/-- Replace all observations below h by h. -/
def Clip (m h r:ℕ):Prop :=
  0<r ∧ ∀n,0<n → max h (tau m (n+r))=max h (tau m n)

theorem Clip.of_full (hm:1<m) (H:SetPeriod m r) (h:ℕ):Clip m h r:=by
  have E:=(setPeriod_iff hm).mp H
  exact ⟨E.1,fun n hn=>by rw [E.2 n hn]⟩

theorem clip_iff (hr:0<r):
    Clip m h r ↔ ∀d:ℕ,h<d → Period m d r:=by
  constructor
  · intro H d e
    exact ⟨hr,fun n hn=>by have :=H.2 _ hn;omega⟩
  intro F
  refine ⟨hr,fun n hn=>?_⟩
  rcases le_or_gt (tau m n) h with D|D
  · by_cases T:tau m (n+r)≤h
    · omega
    have :=(F (tau m (n+r)) (by omega)).2 n hn
    omega
  have :=(F _ D).2 n hn
  have :=(F (tau m (n+r)) (by omega)).2 n hn
  omega

theorem Clip.observe (H:Clip m h r) (D:h<d):Period m d r:=
  (clip_iff H.1).mp H _ D

theorem Clip.mul (H:Clip m h r) (D:0<k) (B:r∣k):Clip m h k:=by
  apply (clip_iff D).mpr
  intro d V
  obtain ⟨s,rfl⟩:=B
  exact ⟨D,fun n hn=>(H.observe V).shift hn s⟩

theorem Clip.higher (H:Clip m h r) (B:h≤d):Clip m d r:=
  (clip_iff H.1).mpr (fun _ A=>H.observe (B.trans_lt A))

theorem Clip.comparison (H:Clip m h r) (V:h<d)
    (L:∀k,Period m d k ↔ 0<k ∧ r∣k):
    IsLeast {k|Clip m h k} r ∧ ∀k,Clip m h k ↔ 0<k ∧ r∣k:=by
  have X (k:ℕ) (T:Clip m h k): r∣k:=((L k).mp (T.observe V)).2
  exact ⟨⟨H,fun k h=>Nat.le_of_dvd h.1 (X k h)⟩,
    fun k=>⟨fun h=>⟨h.1,X k h⟩,fun h=>H.mul h.1 h.2⟩⟩

end Torus.Cutoff
