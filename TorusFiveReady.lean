import TorusFiveNoMany

/-! The three-block restriction only needs the second color to
    be present in each row to give stability at the first one. -/
namespace Torus.Five.Layer
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (L : Layer T) {i j l k h b c s : K} {x : I}

def Ready (i h : K) := L.Heavy i h ∧ L.Stable i h

theorem present_slope (lev : L.d = 2) (hx : x ∈ L.group i h j)
    (rich : ∀ k, (L.group i b k).Nonempty) (bh : b ≠ h) (s : K) (sn : s ≠ 0) : Outside T x 1 s := by
  let k := j+(b-h)/s
  obtain ⟨y,hy⟩ := rich k
  obtain ⟨mx,ex,u,eu⟩ := L.info hx
  obtain ⟨my,ey,v,ev⟩ := L.info hy
  let z := rep k - rep j + 5*(v-u)
  have dx : (y.val:ℤ)-x.val = 5^1*z := by unfold z;rw [ev,eu];ring
  have q : (5:K) = 0 := by decide
  have ez : (z:K) = (b-h)/s := by simp [z,q,k]
  have nz : (z:K) ≠ 0 := ez.symm ▸ div_ne_zero (sub_ne_zero.mpr bh) sn
  have out : ¬ (25:ℤ) ∣ (y.val:ℤ)-x.val := by
    rintro ⟨d,hd⟩
    exact nz (by rw [show z = 5*d by omega];simp [q])
  apply cover (v:=L.Z y-L.Z x) out dx _ nz
  · rw [Int.cast_sub,ey,ex,ez,mul_div_cancel₀ _ sn]
  rw [L.value y my,L.value x mx,lev]
  ring

theorem ready (ht : Valid T) (lev : L.d=2) (p : L.Heavy i h)
    (r : ∀ k, (L.group i b k).Nonempty) (ne : b ≠ h) : L.Ready i h :=
  ⟨p,fun _ _ hx _ hy => L.frozen ht (d:=1) lev hx hy (L.present_slope lev hx r ne)⟩

theorem ready_trio (ht : Valid T) (il : i ≠ l) (ik : i ≠ k)
    (p : L.Ready i h) (q : L.Ready l b) (r : L.Ready k c)
    (sn : s ≠ 0) (e : b = h+s*(l-i)) (d : c = h+s*(k-i))
    (big : L.Marked i h) : l = k := by
  by_contra lk
  let f (z : K) := h+s*(z-i)
  let P (z : K) := z=i ∨ z=l ∨ z=k
  have fi : f i = h := by simp [f]
  have fl : f l = b := e.symm
  have fk : f k = c := d.symm
  have pi : P i := Or.inl rfl
  have pl : P l := Or.inr (Or.inl rfl)
  have pk : P k := Or.inr (Or.inr rfl)
  have H (z : K) (hz : P z) : L.Ready z (f z) := by
    rcases hz with g|g|g
    · rw [g,fi];exact p
    · rw [g,fl];exact q
    rw [g,fk];exact r
  obtain ⟨G,_,B,size,_⟩ := L.assemble f P (fun z hz => (H z hz).2)
  have rich (z : K) (hz : P z) : G.heavy z := by
    intro j
    rw [size _ hz]
    exact (H z hz).1 j
  have line (z : K) : G.B z = s*z+(h-s*i) := by rw [B];unfold f;ring
  obtain ⟨j,hj⟩ := big.2
  have three : 3 ≤ (G.cell i j).card := by rw [size _ pi,fi];exact hj
  exact lk (G.trio ht sn il ik (rich i pi) (rich l pl) (rich k pk)
    (line _) (line _) (line _) three)

#print axioms ready_trio
end Torus.Five.Layer
