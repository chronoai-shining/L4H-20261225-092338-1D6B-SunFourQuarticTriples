import Target
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace SunSix

abbrev Quad := Nat × Nat × Nat × Nat
def rep (n : Nat) : Quad → Prop
  | (a,b,c,d) => 5*n = 5*(6*a^4+b^2)+6*c^4+d^2

def scale : Quad → Quad
  | (a,b,c,d) => (2*a,4*b,2*c,4*d)

def shrink : Quad → Quad
  | (a,b,c,d) => (a/2,b/4,c/2,d/4)

private theorem localResidue : ∀ a b c d : Fin 16,
    (5*(6*a.val^4+b.val^2)+6*c.val^4+d.val^2)%16=0 →
    a.val%2=0 ∧ b.val%4=0 ∧ c.val%2=0 ∧ d.val%4=0 := by
  decide +kernel

theorem divisibility {n a b c d : Nat} (h : rep (16*n) (a,b,c,d)) :
    a%2=0 ∧ b%4=0 ∧ c%2=0 ∧ d%4=0 := by
  change 5*(16*n)=5*(6*a^4+b^2)+6*c^4+d^2 at h
  have ha := (Nat.mod_modEq a 16).pow 4 |>.mul_left 6
  have hb := (Nat.mod_modEq b 16).pow 2
  have hc := (Nat.mod_modEq c 16).pow 4 |>.mul_left 6
  have hd := (Nat.mod_modEq d 16).pow 2
  have congruence := (((ha.add hb).mul_left 5).add hc).add hd
  have zero : 5*(6*a^4+b^2)+6*c^4+d^2 ≡ 0 [MOD 16] := by
    rw [←h]
    simp [Nat.ModEq, Nat.mul_mod]
  have arithmetic := localResidue ⟨a%16,by omega⟩ ⟨b%16,by omega⟩
    ⟨c%16,by omega⟩ ⟨d%16,by omega⟩ (by
      simpa only [Nat.ModEq,Nat.zero_mod] using congruence.trans zero)
  change (a%16)%2=0 ∧ (b%16)%4=0 ∧ (c%16)%2=0 ∧ (d%16)%4=0 at arithmetic
  omega

theorem leftInverse (u : Quad) : shrink (scale u) = u := by
  rcases u with ⟨a,b,c,d⟩
  simp only [shrink,scale,Prod.mk.injEq]
  omega

theorem rightInverse {n : Nat} {u : Quad} (h : rep (16*n) u) : scale (shrink u) = u := by
  rcases u with ⟨a,b,c,d⟩
  obtain ⟨ha,hb,hc,hd⟩ := divisibility h
  simp only [shrink,scale,Prod.mk.injEq]
  omega

theorem scale_iff (n : Nat) (u : Quad) : rep (16*n) (scale u) ↔ rep n u := by
  rcases u with ⟨a,b,c,d⟩
  change 5*(16*n) = 5*(6*(2*a)^4+(4*b)^2)+6*(2*c)^4+(4*d)^2 ↔
    5*n=5*(6*a^4+b^2)+6*c^4+d^2
  have eq : 5*(6*(2*a)^4+(4*b)^2)+6*(2*c)^4+(4*d)^2 =
    16*(5*(6*a^4+b^2)+6*c^4+d^2) := by ring
  rw [eq]
  omega

def equiv (n : Nat) : {u : Quad // rep n u} ≃ {u : Quad // rep (16*n) u} where
  toFun u := ⟨scale u.val, (scale_iff n u.val).mpr u.property⟩
  invFun u := ⟨shrink u.val, (scale_iff n (shrink u.val)).mp (by
    rw [rightInverse u.property]
    exact u.property)⟩
  left_inv u := Subtype.ext (leftInverse u.val)
  right_inv u := Subtype.ext (rightInverse u.property)

theorem primitive_suffices
    (seed : ∀ n, n % 16 ≠ 0 → ∃ u, rep n u) :
    ∀ n, ∃ u, rep n u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases zero : n = 0
    · subst n
      exact ⟨(0,0,0,0),rfl⟩
    by_cases divides : n % 16 = 0
    · have lower : n / 16 < n := by omega
      obtain ⟨u,hu⟩ := ih (n/16) lower
      have repScaled := (scale_iff (n/16) u).2 hu
      exact ⟨scale u, (show 16*(n/16)=n by omega) ▸ repScaled⟩
    · exact seed n divides

end SunSix
